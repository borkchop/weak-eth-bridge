# Changes to the vendored files (anthropics/formal-math@487d559, eth/proof, Apache-2.0)

The 95 modules listed in modules.json are copied unchanged, except for these edits made to compile on
Lean v4.34.1 / Mathlib d13f23b (the openai/math pin). Each edit adapts a proof to a Mathlib API change;
no statement was changed.

- networks/Groundwork/Cross/Bit.lean, `abs_prod_le_one`: `prod_le_one` renamed to `prod_le_one₀`
  (Mathlib renamed the version with a nonnegativity hypothesis).
- machines/StepMachines/Prog/GridLoop.lean (3 places) and networks/Groundwork/Grid/Size.lean (2 places):
  `prod_le_prod` renamed to `prod_le_prod₀`.
- machines/ToTuring/Lib/List1.lean (3 places) and machines/ToTuring/Lib/List3.lean: `simp [ih, hfe]` replaced by `simp_all` in the
  `induction l x` step after `cases hfe : f x e` (simp now rewrites `bif` to `if` first).
