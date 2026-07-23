// ─── Global state ────────────────────────────────────────────
let completedSet = new Set();
let treeNodes = [];
let treeEdges = [];

// ─── final spacing (ensures no clipping) ────────────────────
const NODE_WIDTH = 160;          // matches CSS max-width
const NODE_HEIGHT = 140;
const HORIZONTAL_SPACING = 200;  // larger than node width → safe gap
const VERTICAL_SPACING = 220;
const SIBLING_DISTANCE = 1;      // in units of HORIZONTAL_SPACING (Buchheim layout)

// DOM refs
const viewport = document.getElementById('viewport');
const canvasLayer = document.getElementById('canvasLayer');
const nodeLayer = document.getElementById('nodeLayer');
const svgLayer = document.getElementById('svgLayer');
const statsDisplay = document.getElementById('statsDisplay');
const toggleHidden = document.getElementById('toggleHidden');
const searchInput = document.getElementById('searchInput');
const searchDropdown = document.getElementById('searchDropdown');
const recenterBtn = document.getElementById('recenterBtn');
const resetBtn = document.getElementById('resetProgressBtn');
const saveBtn = document.getElementById('saveBtn');
const loadBtn = document.getElementById('loadBtn');
const fileInput = document.getElementById('fileInput');
const saveToast = document.getElementById('saveToast');

let scale = 1, translateX = 0, translateY = 0;
let isDragging = false, dragStartX, dragStartY;

// ─── File‑based save / load ──────────────────────────────────

function saveProgressToFile() {
    const data = Array.from(completedSet);
    const json = JSON.stringify(data, null, 2);
    const blob = new Blob([json], { type: 'application/json' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = 'progress.json';
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
    showToast('✓ Progress saved as progress.json');
}

function loadProgressFromFile() {
    fileInput.click();
}

fileInput.addEventListener('change', function(e) {
    const file = this.files[0];
    if (!file) return;
    const reader = new FileReader();
    reader.onload = function(ev) {
        try {
            const data = JSON.parse(ev.target.result);
            if (Array.isArray(data)) {
                completedSet = new Set(data);
                if (!completedSet.has('spectrum:spectrum')) {
                    completedSet.add('spectrum:spectrum');
                }
                updateClassesAndLines();
                showToast('✓ Progress loaded from file');
            } else {
                showToast('❌ Invalid file format');
            }
        } catch (err) {
            showToast('❌ Failed to parse file');
        }
    };
    reader.readAsText(file);
    this.value = '';
});

function showToast(msg) {
    saveToast.textContent = msg;
    saveToast.classList.add('show');
    clearTimeout(saveToast._timeout);
    saveToast._timeout = setTimeout(() => {
        saveToast.classList.remove('show');
    }, 2000);
}

// ─── Tree computation ──────────────────────────────────────
function getVisibleParent(nodeId, showHidden) {
    let currentId = nodeId;
    while (currentId) {
        const node = rawData.find(n => n[1] === currentId);
        if (!node) return null;
        if (node[2]) {
            const parentNode = rawData.find(n => n[1] === node[2]);
            if (parentNode && (!parentNode[4] || showHidden)) return parentNode[1];
            currentId = node[2];
        } else return null;
    }
    return null;
}

function computeTree() {
    const showHidden = toggleHidden.checked;
    let visibleData = rawData.filter(n => !n[4] || showHidden);

    let nodeMap = {};
    visibleData.forEach(n => {
        nodeMap[n[1]] = {
            category: n[0],
            id: n[1],
            parent: n[2],
            title: n[3],
            isHidden: !!n[4],
            desc: n[5],
            children: [],
            x: 0,
            y: 0,
            // temp fields used only during layout (Buchheim/Walker algorithm)
            prelim: 0, mod: 0, shift: 0, change: 0,
            ancestor: null, thread: null, number: 0, parentRef: null
        };
    });

    let roots = [];
    visibleData.forEach(n => {
        const visualParentId = getVisibleParent(n[1], showHidden);
        if (visualParentId && nodeMap[visualParentId]) {
            nodeMap[visualParentId].children.push(nodeMap[n[1]]);
        } else {
            roots.push(nodeMap[n[1]]);
        }
    });

    // ── Compact tree layout (Reingold-Tilford / Buchheim algorithm) ──
    // Unlike a naive "reserve width = total descendant leaf count" approach,
    // this only pushes siblings apart as much as needed to avoid overlap at
    // each level, so deep/bushy branches no longer force huge empty gaps
    // near the top of the tree where nothing has diverged yet.

    // Virtual root so multiple real roots are laid out together consistently
    const virtualRoot = {
        children: roots, x: 0, y: 0, prelim: 0, mod: 0, shift: 0, change: 0,
        ancestor: null, thread: null, number: 0, parentRef: null
    };
    virtualRoot.ancestor = virtualRoot;
    (function initNode(node, parent, idx) {
        node.ancestor = node;
        node.number = idx;
        node.parentRef = parent;
        node.children.forEach((c, i) => initNode(c, node, i));
    })(virtualRoot, null, 0);

    function leftSibling(v) {
        if (!v.parentRef) return null;
        return v.number > 0 ? v.parentRef.children[v.number - 1] : null;
    }
    function nextLeft(v) { return v.children.length ? v.children[0] : v.thread; }
    function nextRight(v) { return v.children.length ? v.children[v.children.length - 1] : v.thread; }

    function moveSubtree(wLeft, wRight, shift) {
        const subtrees = wRight.number - wLeft.number;
        wRight.change -= shift / subtrees;
        wRight.shift += shift;
        wLeft.change += shift / subtrees;
        wRight.prelim += shift;
        wRight.mod += shift;
    }
    function executeShifts(v) {
        let shift = 0, change = 0;
        for (let i = v.children.length - 1; i >= 0; i--) {
            const w = v.children[i];
            w.prelim += shift;
            w.mod += shift;
            change += w.change;
            shift += w.shift + change;
        }
    }
    function ancestorFn(vim, v, defaultAncestor) {
        if (v.parentRef.children.includes(vim.ancestor)) return vim.ancestor;
        return defaultAncestor;
    }
    function apportion(v, defaultAncestor) {
        const w = leftSibling(v);
        if (w) {
            let vip = v, vop = v;
            let vim = w, vom = v.parentRef.children[0];
            let sip = v.mod, sop = v.mod;
            let sim = vim.mod, som = vom.mod;
            while (nextRight(vim) && nextLeft(vip)) {
                vim = nextRight(vim);
                vip = nextLeft(vip);
                vom = nextLeft(vom);
                vop = nextRight(vop);
                vop.ancestor = v;
                const shift = (vim.prelim + sim) - (vip.prelim + sip) + SIBLING_DISTANCE;
                if (shift > 0) {
                    moveSubtree(ancestorFn(vim, v, defaultAncestor), v, shift);
                    sip += shift;
                    sop += shift;
                }
                sim += vim.mod;
                sip += vip.mod;
                som += vom.mod;
                sop += vop.mod;
            }
            if (nextRight(vim) && !nextRight(vop)) {
                vop.thread = nextRight(vim);
                vop.mod += sim - sop;
            }
            if (nextLeft(vip) && !nextLeft(vom)) {
                vom.thread = nextLeft(vip);
                vom.mod += sip - som;
                defaultAncestor = v;
            }
        }
        return defaultAncestor;
    }
    function firstWalk(v) {
        if (v.children.length === 0) {
            const w = leftSibling(v);
            v.prelim = w ? w.prelim + SIBLING_DISTANCE : 0;
        } else {
            let defaultAncestor = v.children[0];
            v.children.forEach(w => {
                firstWalk(w);
                defaultAncestor = apportion(w, defaultAncestor);
            });
            executeShifts(v);
            const midpoint = (v.children[0].prelim + v.children[v.children.length - 1].prelim) / 2;
            const w = leftSibling(v);
            if (w) {
                v.prelim = w.prelim + SIBLING_DISTANCE;
                v.mod = v.prelim - midpoint;
            } else {
                v.prelim = midpoint;
            }
        }
    }
    function secondWalk(v, m, depth) {
        v.x = (v.prelim + m) * HORIZONTAL_SPACING;
        v.y = depth * VERTICAL_SPACING;
        v.children.forEach(w => secondWalk(w, m + v.mod, depth + 1));
    }

    firstWalk(virtualRoot);
    secondWalk(virtualRoot, 0, -1); // depth -1 so real roots land at depth 0

    treeNodes = Object.values(nodeMap);
    treeEdges = [];
    treeNodes.forEach(node => {
        node.children.forEach(child => {
            treeEdges.push({ source: node, target: child });
        });
    });
}

// ─── Render ──────────────────────────────────────────────────
function renderDOM() {
    nodeLayer.innerHTML = '';
    let svgHTML = '';

    treeEdges.forEach(edge => {
        const s = edge.source;
        const t = edge.target;
        const path = `M ${s.x} ${s.y} C ${s.x} ${s.y + 100}, ${t.x} ${t.y - 100}, ${t.x} ${t.y}`;
        const safeId = t.id.replace(/[:/]/g, '-');
        svgHTML += `<path id="path-${safeId}" class="connection" d="${path}" />`;
    });
    svgLayer.innerHTML = svgHTML;

    treeNodes.forEach(node => {
        const el = document.createElement('div');
        const safeId = node.id.replace(/[:/]/g, '-');
        el.id = `node-${safeId}`;
        el.className = `node ${node.isHidden ? 'is-secret' : ''}`;
        el.style.left = `${node.x}px`;
        el.style.top = `${node.y}px`;

        el.onmousedown = (e) => e.stopPropagation();
        el.onclick = () => { toggleNode(node.id); };

        const secretBadge = node.isHidden ? `<span class="badge-secret">SECRET</span>` : '';
        const descText = node.desc ? node.desc : 'Complete the objective to unlock this advancement.';
        const idDisplay = `<div style="margin-top: 4px;"><span class="req-title">Advancement ID:</span><br><span class="code-id">#${node.id}</span></div>`;

        el.innerHTML = `
            <div class="node-header">
                <span class="node-title">${node.title} ${secretBadge}</span>
                <span class="node-cat">${node.category}</span>
            </div>
            <div class="node-desc-container">
                <div class="node-desc">
                    ${descText}
                    ${idDisplay}
                </div>
            </div>
        `;
        nodeLayer.appendChild(el);
    });
}

// ─── Update classes & lines ──────────────────────────────
function updateClassesAndLines() {
    let totalVisible = treeNodes.length;
    let totalDone = 0;
    const showHidden = toggleHidden.checked;

    treeNodes.forEach(node => {
        const safeId = node.id.replace(/[:/]/g, '-');
        const isDone = completedSet.has(node.id);
        const nodeEl = document.getElementById(`node-${safeId}`);
        const pathEl = document.getElementById(`path-${safeId}`);

        const visualParentId = getVisibleParent(node.id, showHidden);
        const parentDone = visualParentId ? completedSet.has(visualParentId) : true;
        const isAvailable = parentDone && !isDone;

        if (isDone) totalDone++;

        if (nodeEl) {
            nodeEl.classList.remove('completed', 'available');
            if (isDone) nodeEl.classList.add('completed');
            else if (isAvailable) nodeEl.classList.add('available');
        }

        if (pathEl) {
            pathEl.classList.remove('conn-locked', 'conn-available', 'conn-completed');
            if (isDone) pathEl.classList.add('conn-completed');
            else if (isAvailable) pathEl.classList.add('conn-available');
            else pathEl.classList.add('conn-locked');
        }
    });

    statsDisplay.innerText = `Completed: ${totalDone} / ${totalVisible} (Visible)`;
}

// ─── Toggle node ──────────────────────────────────────────
function toggleNode(id) {
    if (completedSet.has(id)) {
        completedSet.delete(id);
    } else {
        completedSet.add(id);
    }
    updateClassesAndLines();
}

// ─── Search ────────────────────────────────────────────────
searchInput.addEventListener('input', function() {
    const query = this.value.toLowerCase();
    searchDropdown.innerHTML = '';

    treeNodes.forEach(node => {
        const el = document.getElementById(`node-${node.id.replace(/[:/]/g, '-')}`);
        if (el) el.classList.remove('search-focus');
    });

    if (query === '') {
        searchDropdown.style.display = 'none';
        return;
    }

    let matches = treeNodes.filter(node =>
        node.title.toLowerCase().includes(query) ||
        (node.desc && node.desc.toLowerCase().includes(query)) ||
        node.id.toLowerCase().includes(query)
    );

    if (matches.length > 0) {
        searchDropdown.style.display = 'flex';
        matches.slice(0, 10).forEach(node => {
            const item = document.createElement('div');
            item.className = 'dropdown-item';
            const secretBadge = node.isHidden ? '<span class="badge-secret">SECRET</span>' : '';
            item.innerHTML = `
                <div class="dropdown-title">${node.title} ${secretBadge}</div>
                <div class="dropdown-id">#${node.id}</div>
            `;
            item.onclick = () => {
                searchDropdown.style.display = 'none';
                searchInput.value = node.title;
                jumpToNode(node.id);
            };
            searchDropdown.appendChild(item);
        });
    } else {
        searchDropdown.style.display = 'none';
    }
});

function jumpToNode(id) {
    const node = treeNodes.find(n => n.id === id);
    if (!node) return;

    const el = document.getElementById(`node-${node.id.replace(/[:/]/g, '-')}`);
    if (el) el.classList.add('search-focus');

    scale = 1.2;
    translateX = (window.innerWidth / 2) - (node.x * scale);
    translateY = (window.innerHeight / 2) - (node.y * scale);
    applyTransform();
}

// ─── Viewport transforms ──────────────────────────────────
function applyTransform() {
    canvasLayer.style.transform = `translate(${translateX}px, ${translateY}px) scale(${scale})`;
}

// ─── Zoom & drag ──────────────────────────────────────────
viewport.addEventListener('wheel', (e) => {
    e.preventDefault();
    const zoomSensitivity = 0.0015;
    const delta = -e.deltaY * zoomSensitivity;
    let newScale = scale * Math.exp(delta);
    newScale = Math.min(Math.max(0.1, newScale), 3);

    const rect = viewport.getBoundingClientRect();
    const mouseX = e.clientX - rect.left;
    const mouseY = e.clientY - rect.top;

    translateX = mouseX - (mouseX - translateX) * (newScale / scale);
    translateY = mouseY - (mouseY - translateY) * (newScale / scale);
    scale = newScale;
    applyTransform();
}, { passive: false });

viewport.addEventListener('mousedown', (e) => {
    isDragging = true;
    dragStartX = e.clientX - translateX;
    dragStartY = e.clientY - translateY;
});

window.addEventListener('mousemove', (e) => {
    if (!isDragging) return;
    translateX = e.clientX - dragStartX;
    translateY = e.clientY - dragStartY;
    applyTransform();
});

window.addEventListener('mouseup', () => { isDragging = false; });

// ─── Toggle hidden ────────────────────────────────────────
toggleHidden.addEventListener('change', () => {
    initTree();
});

// ─── Recenter ──────────────────────────────────────────────
function resetView() {
    const root = treeNodes.find(n => n.id === "spectrum:spectrum");
    if (root) {
        scale = 1;
        translateX = (window.innerWidth / 2) - root.x;
        translateY = 120;
        applyTransform();
    }
}
recenterBtn.addEventListener('click', resetView);

// ─── Reset Progress ──────────────────────────────────────
resetBtn.addEventListener('click', () => {
    if (confirm('Reset all progress? This cannot be undone.')) {
        completedSet = new Set(['spectrum:spectrum']);
        updateClassesAndLines();
        showToast('✓ Progress reset');
    }
});

// ─── Save / Load event listeners ──────────────────────────
saveBtn.addEventListener('click', saveProgressToFile);
loadBtn.addEventListener('click', loadProgressFromFile);

// ─── Init ──────────────────────────────────────────────────
function initTree() {
    computeTree();
    renderDOM();
    updateClassesAndLines();
    setTimeout(resetView, 50);
}

// ─── Start ─────────────────────────────────────────────────
completedSet = new Set(['spectrum:spectrum']);
initTree();