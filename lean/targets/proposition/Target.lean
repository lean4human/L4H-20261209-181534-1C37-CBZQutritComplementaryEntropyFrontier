import Mathlib

open scoped BigOperators ComplexOrder Matrix

/-- The input, output, and environment all have dimension three. Rows are indexed by
(output, environment) and columns by input. -/
abbrev QutritEntropyFrontier.Dilation := Matrix (Fin 3 × Fin 3) (Fin 3) ℂ

def QutritEntropyFrontier.IsIsometry (V : QutritEntropyFrontier.Dilation) : Prop :=
  V.conjTranspose * V = 1

/-- Exchanging the output and environment gives the complementary channel. -/
def QutritEntropyFrontier.swap (V : QutritEntropyFrontier.Dilation) :
    QutritEntropyFrontier.Dilation :=
  V.submatrix Prod.swap id

/-- The columns are the vectorized Kraus operators in (input, output) order. -/
def QutritEntropyFrontier.choiFactor (V : QutritEntropyFrontier.Dilation) :
    Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun p e => V (p.2, e) p.1

/-- The trace-one Choi matrix for an isometric dilation. -/
noncomputable def QutritEntropyFrontier.choiState (V : QutritEntropyFrontier.Dilation) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  let R := QutritEntropyFrontier.choiFactor V
  (1 / 3 : ℝ) • (R * R.conjTranspose)

theorem QutritEntropyFrontier.choiHermitian (V : QutritEntropyFrontier.Dilation) :
    (QutritEntropyFrontier.choiState V).IsHermitian :=
  ((Matrix.posSemidef_self_mul_conjTranspose (QutritEntropyFrontier.choiFactor V)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 3)).isHermitian

/-- The von Neumann entropy of the normalized Choi matrix, in nats. -/
noncomputable def QutritEntropyFrontier.mapEntropy (V : QutritEntropyFrontier.Dilation) : ℝ :=
  ∑ i, Real.negMulLog ((QutritEntropyFrontier.choiHermitian V).eigenvalues i)

noncomputable def QutritEntropyFrontier.h (a : ℝ) : ℝ :=
  Real.binEntropy a

noncomputable def QutritEntropyFrontier.g (a : ℝ) : ℝ :=
  ∑ i : Fin 3, Real.negMulLog ((![1 / 3 + a, 1 / 3, 1 / 3 - a] : Fin 3 → ℝ) i)

open QutritEntropyFrontier

/-- Conjecture 1, with the sign corrected in Eq. (20) and with the endpoints
described in the source. Both lower bounds are sharp at every parameter. -/
def wishpool_target_prop : Prop :=
  (∀ V : Dilation, IsIsometry V →
    ∀ a : ℝ, a ∈ Set.Icc 0 (1 / 3 : ℝ) →
      (mapEntropy V ≤ h a → g a ≤ mapEntropy (swap V)) ∧
      (mapEntropy (swap V) ≤ h a → g a ≤ mapEntropy V)) ∧
  (∀ a : ℝ, a ∈ Set.Icc 0 (1 / 3 : ℝ) →
    (∃ V : Dilation, IsIsometry V ∧ mapEntropy V = h a ∧ mapEntropy (swap V) = g a) ∧
    (∃ V : Dilation, IsIsometry V ∧ mapEntropy V = g a ∧ mapEntropy (swap V) = h a))
