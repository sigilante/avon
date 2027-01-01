# Papers

| directory | paper |
|---|---|
| [`avon-runtime/`](avon-runtime/main.pdf) | *Avon: A Runtime for the Pure Combinator Calculus in Which Every Acceleration Carries a Licence.* The systems paper. |
| [`jets-you-can-prove/`](jets-you-can-prove/main.pdf) | *Jets You Can Prove: Licensed Acceleration for a Zero-Knowledge Combinator Machine.* With lean-ski. |

Each directory holds `main.tex`, `refs.bib` and the built `main.pdf`.  To rebuild one, run `latexmk -pdf main.tex` in its directory.

Both are drafts.  Each was written from this repository's documents and Lean files, and from lean-ski's at the revision `tests/pins.sh` names; no measurement was re-run and no proof re-checked for them.  Each paper's last section lists what it rests on, and its bibliography marks the entries whose data were not checked against the source.
