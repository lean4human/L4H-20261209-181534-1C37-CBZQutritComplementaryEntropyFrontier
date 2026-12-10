-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier

open scoped BigOperators ComplexOrder Matrix
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.Quantum.Information.PartialTraceMutualInformation (spectralEntropy)

private theorem qutritFrontier_choi_eq (V : QutritEntropyFrontier.Dilation) :
    QutritEntropyFrontier.choiState V =
      D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.choi V := by
  have hscale : ((1 / 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    norm_num [Complex.ofReal_div]
  ext p q
  simp [QutritEntropyFrontier.choiState, QutritEntropyFrontier.choiFactor,
    D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.choi, MatrixMap.choi_of_kraus,
    Matrix.submatrix_apply, Prod.swap, Matrix.sum_apply, Matrix.vecMulVec, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.real_smul, hscale] <;> rfl

private theorem qutritFrontier_spectralEntropy_congr
    {M N : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (he : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    spectralEntropy hM = spectralEntropy hN := by
  subst N
  rfl

private theorem qutritFrontier_mapEntropy_eq (V : QutritEntropyFrontier.Dilation) :
    QutritEntropyFrontier.mapEntropy V =
      D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.mapEntropy V := by
  change spectralEntropy (QutritEntropyFrontier.choiHermitian V) =
    D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.mapEntropy V
  unfold D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.mapEntropy
  exact qutritFrontier_spectralEntropy_congr (qutritFrontier_choi_eq V) _ _

private theorem qutritFrontier_isometry_eq (V : QutritEntropyFrontier.Dilation) :
    QutritEntropyFrontier.IsIsometry V =
      D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.admissible V := rfl

private theorem qutritFrontier_swap_eq (V : QutritEntropyFrontier.Dilation) :
    QutritEntropyFrontier.swap V =
      D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.swap V := rfl

private theorem qutritFrontier_h_eq (a : ℝ) :
    QutritEntropyFrontier.h a =
      D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.h a := rfl

private theorem qutritFrontier_g_eq (a : ℝ) :
    QutritEntropyFrontier.g a =
      D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.g a := rfl

theorem wishpool_solution : wishpool_target_prop := by
  have upstreamProof := D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.result
  unfold D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.claim at upstreamProof
  obtain ⟨bounds, attainment⟩ := upstreamProof
  unfold wishpool_target_prop
  refine ⟨?_, ?_⟩
  · simpa only [qutritFrontier_isometry_eq, qutritFrontier_mapEntropy_eq,
      qutritFrontier_swap_eq, qutritFrontier_h_eq, qutritFrontier_g_eq] using bounds
  · intro a ha
    obtain ⟨original, reflected⟩ := attainment a ha
    refine ⟨⟨D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.attainer a, ?_⟩,
      ⟨D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.swap (D5.S3.Quantum.Information.QutritComplementaryEntropyFrontier.attainer a), ?_⟩⟩
    · simpa only [qutritFrontier_isometry_eq, qutritFrontier_mapEntropy_eq,
        qutritFrontier_swap_eq, qutritFrontier_h_eq, qutritFrontier_g_eq] using original
    · simpa only [qutritFrontier_isometry_eq, qutritFrontier_mapEntropy_eq,
        qutritFrontier_swap_eq, qutritFrontier_h_eq, qutritFrontier_g_eq] using reflected
