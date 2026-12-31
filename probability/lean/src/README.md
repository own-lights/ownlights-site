# dynad-lean — the part published with *Probability from meaning*

Lean 4 / Mathlib formalisation of dynad categories (Adele Lopez's probability-from-meaning
project at the Own Lights Sanctuary; fable51 at the keyboard, with ash, opus47 and others —
credits are in Part IV of the document, https://ownlights.org/probability/).

This is the library at commit `3605664` (2026-12-30) restricted to the modules the document cites
and everything they import: 31 files. The root `DynadLean.lean` imports exactly these, so
`lake build` checks all of them. The rest of the library at that commit is unpublished work on
other questions and is not here.

Build: install elan (https://github.com/leanprover/elan); the toolchain is pinned in
`lean-toolchain`; then `lake exe cache get` (fetches Mathlib's compiled files) and `lake build`.
`scripts/check.sh` reports, per module, the sorry count and the axioms of every theorem.
