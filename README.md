# Sublinear reordering buffers for temporal approximate EF1

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25133661.svg)](https://doi.org/10.5281/zenodo.25133661)

A research preprint by **Yuanhongde Wang** ([ORCID](https://orcid.org/0009-0002-0915-1481)).

[Paper](paper/general.pdf) · [TeX](paper/general.tex) · [Lean declarations](lean/GAudit.lean) · [Build log](verification/build.log)

## Result

Each incoming item is indivisible. All agents' values for that item become known on arrival. The algorithm may change the order of allocation but never retract an assignment. The buffer counts **unassigned items**, not the space used by counters or arithmetic.

For each fixed number of agents **n ≥ 2** and fixed **0 < β < 1**, let N ≥ 1 be a known upper bound on the number of distinct values in any one agent's row. Put d = 3^(n−1) and q = n(n+1).

A deterministic algorithm needs at most **O(N^(d/(d+1))) = o(N)** buffered items, with the implicit constant depending on n and β. This holds for goods only and, separately, for chores only. Additive values may include zero; agents need not have the same levels.

| Release rule | When β-EF1 is guaranteed |
| --- | --- |
| Any batch (DAB) | Every tick |
| At most one item per tick (SAS) | Every q-th tick, every q-th assignment, and completion |

Use N = min(k,m) if both the personalized level bound k and horizon m are known; use N = k for an unknown horizon, or N = m for an arbitrary stream of known positive length. The sets of levels need not be known in advance.

The theorem addresses the **smaller-buffer approximation direction** in §6 of Amanatidis, Giaconi, Markakis & Protopapas, [Online Fair Division Meets Reordering Buffers](https://arxiv.org/abs/2607.01159v2) (NeurIPS 2026; [model and definitions](https://arxiv.org/pdf/2607.01159v2#page=4), [open questions](https://arxiv.org/pdf/2607.01159v2#page=22)). It does not settle the separate exact-EF1 problem at β = 1, the mixed-sign case, an optimal exponent, an arbitrary prescribed checkpoint period, or uniform sublinearity as n grows. It does not bound how long an individual item can wait.

Shares in the corollary are computed on **allocated items only**, not the entire arrival prefix. Each agent gets at least β/(β+n−1) of its goods maximin share, or incurs at most (n+(n−1)β)/(1+(n−1)β) times its chores minimax cost share at the same checkpoints.

## How the construction works

A successful matching assigns one packet. Repeated matching failures reveal many genuine value levels from one agent's row. These levels pay for larger updates; the algorithm reserves ordered packets to handle later ones. Different agents may put the reserved packets in opposite orders. The joint selection lemma finds a compatible choice without requiring a common order. For chores, reversing the order of choice on the last reserved packets keeps the two parts of the final allocation from each needing their own deletion.

## What is checked

- [Uniform search](lean/GUniform.lean), [free-set trichotomy](lean/GTrichotomy.lean), [Hall extraction](lean/GHall.lean), [thinning](lean/GThin.lean), [joint choice](lean/GIntervals.lean), [rank charges](lean/GCharge.lean), [physical indices](lean/GIndices.lean) and [clock bounds](lean/GTime.lean) are proved in Lean. Uniform search uses a convenient larger u = s(t+1) satisfying the required power bound. The least admissible u in the paper needs no more space. The existence lemma for the extremal chain and the constructive search in §3 need not choose the same subset.
- [Rotation and passive charges](lean/GAccount.lean), [active exemptions](lean/GReserve.lean), [packet bridge](lean/GBridge.lean), [greedy prefixes](lean/GDrain.lean), [chore terminal guards](lean/GChore.lean), [final inequalities](lean/GFinal.lean) and [share inequalities](lean/GSMMS.lean) cover the row accounting. The paper supplies the assembly into the online algorithm, including the interpretation of mathematical records as physical items. This is **not** an end-to-end verification of an executable.
- [Exact transaction tests](verification/paired.py) check matchings and Hall exits, thinning and serialization, plus three-agent traces with 78,817 goods and 78,818 chores at β = 1/18. The latter deliberately issue certified updates early, without waiting for the large asymptotic sufficient width, and drain every item. See [expected output](verification/paired.log).
- [Independent integer tests](verification/ledger.py) do not import the transaction code. They check 29,523 ordered rows, 392,262 prefix comparisons per sign, 122,994 guarded-terminal cases, 408,166 share checks and negative controls; see [expected counts](verification/ledger.json). These are regression tests, not proofs of a uniform theorem.

## Reproduction

Use Bash, standard Python 3 without optimization, and Lean 4.33.1 with the committed Mathlib manifest. From this directory:

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -B verification/paired.py | diff -u verification/paired.log -
python3 -B verification/ledger.py | diff -u verification/ledger.json -
cd lean
lake exe cache get   # if the pinned dependencies are not yet cached
lake build Sublinear
```

A clean project build with prebuilt dependencies passed in 18.166 s (23 source modules, warnings treated as errors). All 120 axiom queries reported only standard dependencies drawn from `propext`, `Classical.choice`, `Quot.sound`. The time is an observation, not a runtime guarantee.

Research preprint, not peer-reviewed. AI assistance was used in exploration, drafting, implementation and verification. [MIT license](LICENSE).
