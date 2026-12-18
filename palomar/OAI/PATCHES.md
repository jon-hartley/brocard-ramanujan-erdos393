# Changes to OpenAI's files

The `OAI/` folder is the subset of `openai/math` (revision `d8a83e95f2784780115951f4e26343f0de305676`,
Apache License 2.0, see `OAI/LICENSE`) that the proofs import, ported from Lean 4.34.1 /
Mathlib `d13f23b7` to the toolchain in `lean-toolchain`. Only these lines were changed:

* `NumberTheory/Transcendence/Arith/Place/Defs.lean`: `AddMonoid.fg_of_addGroup_fg` (removed from
  Mathlib) replaced by `AddGroup.fg_iff_addMonoid_fg.mp inferInstance`, twice.
* `NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean`: `Submonoid.FG` is now
  `IsMulFG`; `obtain ⟨s, rfl⟩ := hP` became `obtain ⟨s, rfl⟩ := Submonoid.isMulFG_iff.mp hP`.
* `NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean`: the same `IsMulFG` change, in
  two places (`Submonoid.isMulFG_iff.mpr ⟨…⟩` and `Submonoid.isMulFG_iff.mp (fg_cut w fg)`).
* `NumberTheory/Transcendence/Arith/Place/Value.lean`: in `toNNReal_exp`, `simp [WithZero.exp]`
  became `simp only [WithZero.log_exp]`.
