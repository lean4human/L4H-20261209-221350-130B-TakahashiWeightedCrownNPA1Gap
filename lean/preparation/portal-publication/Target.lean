import Mathlib

open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The matrix algebra of a two-dimensional complex Hilbert space. -/
abbrev WeightedCrownGapTarget.QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The Pauli `X` matrix. -/
def WeightedCrownGapTarget.qubitX : WeightedCrownGapTarget.QubitMatrix := !![0, 1; 1, 0]

/-- The Pauli `Z` matrix. -/
def WeightedCrownGapTarget.qubitZ : WeightedCrownGapTarget.QubitMatrix := !![1, 0; 0, -1]

open WeightedCrownGapTarget

/-- Use the same classical decidability instance as the fixed upstream definitions. -/
noncomputable local instance weightedCrownGapDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Vertices are the two hubs and the n leaves. -/
noncomputable def WeightedCrownGapTarget.a (n : ℕ) : (Option (Option (Fin n))) := none

noncomputable def WeightedCrownGapTarget.b (n : ℕ) : (Option (Option (Fin n))) := some none

noncomputable def WeightedCrownGapTarget.leaf {n : ℕ} (i : Fin n) : (Option (Option (Fin n))) := some (some i)

noncomputable def WeightedCrownGapTarget.site {n : ℕ} (i : (Option (Option (Fin n)))) (A : Matrix (Fin 2) (Fin 2) ℂ) : (Matrix (Option (Option (Fin n)) → Fin 2) (Option (Option (Fin n)) → Fin 2) ℂ) :=
  fun s t => ∏ k, if k = i then A (s k) (t k) else if s k = t k then 1 else 0

noncomputable def WeightedCrownGapTarget.singlet {n : ℕ} (i j : (Option (Option (Fin n)))) : (Matrix (Option (Option (Fin n)) → Fin 2) (Option (Option (Fin n)) → Fin 2) ℂ) :=
  (1 / 4 : ℂ) • (1 - site i qubitX * site j qubitX - site i (Complex.I • (qubitX * qubitZ)) * site j (Complex.I • (qubitX * qubitZ)) - site i qubitZ * site j qubitZ)

/-- The weighted Hamiltonian in equation (C1). -/
noncomputable def WeightedCrownGapTarget.crownH (n : ℕ) (x : ℝ) : (Matrix (Option (Option (Fin n)) → Fin 2) (Option (Option (Fin n)) → Fin 2) ℂ) :=
  (x : ℂ) • singlet (a n) (b n) + ∑ i : Fin n, (singlet (a n) (leaf i) + singlet (b n) (leaf i))

noncomputable def WeightedCrownGapTarget.lambdaMax {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ v : EuclideanSpace ℂ ι, v ≠ 0 ∧
    r = (∑ i, star (v i) * (H.mulVec v) i).re / ‖v‖^2}

/-- The two boundaries of the strict interval and the weights on all unordered pairs. -/
noncomputable def WeightedCrownGapTarget.L (n : ℕ) : ℝ := ((n : ℝ) + 2)^2 / (4 * ((n : ℝ) + 1))

noncomputable def WeightedCrownGapTarget.U (n : ℕ) : ℝ := ((n : ℝ) + 2) / 3


noncomputable def WeightedCrownGapTarget.crownWeight (n : ℕ) (x : ℝ) (e : {s : Finset (Option (Option (Fin n))) // s.card = 2}) : ℝ :=
  if a n ∈ e.val ∧ b n ∈ e.val then x
  else if a n ∈ e.val ∨ b n ∈ e.val then 1 else 0

/-- Real level-one projector moment constraints from equations (26)-(30). -/
noncomputable def WeightedCrownGapTarget.npa1Feasible {n : ℕ} (M : Matrix (Option ({s : Finset (Option (Option (Fin n))) // s.card = 2})) (Option ({s : Finset (Option (Option (Fin n))) // s.card = 2})) ℝ) : Prop :=
  M.IsSymm ∧ M.PosSemidef ∧ M none none = 1 ∧
  (∀ e : {s : Finset (Option (Option (Fin n))) // s.card = 2}, M (some e) (some e) = M none (some e)) ∧
  (∀ e f g : {s : Finset (Option (Option (Fin n))) // s.card = 2}, (e.val ∩ f.val).card = 1 → g.val = symmDiff e.val f.val →
    M (some e) (some f) + M (some f) (some e) =
      (M none (some e) + M none (some f) - M none (some g)) / 2)


noncomputable def WeightedCrownGapTarget.objective {n : ℕ} (x : ℝ) (M : Matrix (Option ({s : Finset (Option (Option (Fin n))) // s.card = 2})) (Option ({s : Finset (Option (Option (Fin n))) // s.card = 2})) ℝ) : ℝ :=
  ∑ e, crownWeight n x e * M none (some e)

noncomputable def WeightedCrownGapTarget.npa1Value (n : ℕ) (x : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ M : Matrix (Option ({s : Finset (Option (Option (Fin n))) // s.card = 2})) (Option ({s : Finset (Option (Option (Fin n))) // s.card = 2})) ℝ,
    npa1Feasible M ∧ r = objective x M}

/-- Appendix C.1 of arXiv:2307.15688v3, p. 33, strict intermediate region. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ x : ℝ, L n < x → x < U n →
    lambdaMax (crownH n x) < npa1Value n x
