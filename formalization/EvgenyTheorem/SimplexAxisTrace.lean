import EvgenyTheorem.GeneralAxes

/-!
# Holonomy trace of two rotated edges about arbitrary real axes

For two rotations `U_n = realAxisRotation n θ` and `U_m = realAxisRotation m θ` about real
unit axes `n`, `m`,

  Tr (U_n * U_mᴴ) = 2 cos²(θ/2) + 2 sin²(θ/2) (n · m),

and a control rotation `U_c` about any axis gives `Tr (U_c * U_cᴴ) = 2`, so the
difference is `-2 sin²(θ/2) (1 - n · m)`. This is the holonomy trace used for the
4-cycles with two rotated edges in `docs/SG_SIMPLEX_H4_PROOF.md`, Section 4.
-/

namespace EvgenyTheorem

theorem complex_I_sq' : Complex.I ^ 2 = -1 := by
  rw [pow_two, Complex.I_mul_I]

/-- Trace of a product of two rotations written with abstract coefficients. -/
theorem trace_rotation_mul_adjoint_aux (σ τ : Matrix C2 C2 ℂ) (c s : ℂ) :
    Matrix.trace
        ((c • (1 : Matrix C2 C2 ℂ) - (Complex.I * s) • σ) *
          (c • (1 : Matrix C2 C2 ℂ) - (Complex.I * -s) • τ)) =
      2 * c ^ 2 + s ^ 2 * Matrix.trace (σ * τ) +
        Complex.I * c * s * (Matrix.trace τ - Matrix.trace σ) := by
  have hI := complex_I_sq'
  first
    | (simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
       linear_combination
        (-(s ^ 2) * (σ 0 0 * τ 0 0 + σ 0 1 * τ 1 0 + σ 1 0 * τ 0 1 + σ 1 1 * τ 1 1)) * hI)
    | (simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
       linear_combination
        (-(s ^ 2) * (σ 0 0 * τ 0 0 + σ 0 1 * τ 1 0 + σ 1 0 * τ 0 1 + σ 1 1 * τ 1 1)) * hI)
    | (simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
       ring_nf
       simp [hI]
       ring)

/-- Trace of `su2Rotation σ θ * (su2Rotation τ θ)ᴴ` for a Hermitian `τ`. -/
theorem trace_su2Rotation_mul_adjoint (σ τ : Matrix C2 C2 ℂ)
    (hτ : Matrix.conjTranspose τ = τ) (θ : ℝ) :
    Matrix.trace (su2Rotation σ θ * Matrix.conjTranspose (su2Rotation τ θ)) =
      2 * (Complex.ofReal (Real.cos (θ / 2))) ^ 2 +
        (Complex.ofReal (Real.sin (θ / 2))) ^ 2 * Matrix.trace (σ * τ) +
        Complex.I * Complex.ofReal (Real.cos (θ / 2)) * Complex.ofReal (Real.sin (θ / 2)) *
          (Matrix.trace τ - Matrix.trace σ) := by
  rw [su2Rotation_conjTranspose_of_hermitian τ hτ θ]
  have key : su2Rotation τ (-θ) =
      (Complex.ofReal (Real.cos (θ / 2))) • (1 : Matrix C2 C2 ℂ) -
        (Complex.I * -(Complex.ofReal (Real.sin (θ / 2)))) • τ := by
    unfold su2Rotation
    rw [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  rw [key]
  unfold su2Rotation
  exact trace_rotation_mul_adjoint_aux σ τ (Complex.ofReal (Real.cos (θ / 2)))
    (Complex.ofReal (Real.sin (θ / 2)))

/-- The Pauli matrix of a real axis is traceless. -/
theorem trace_realAxisPauli (n : RealAxis3) : Matrix.trace (realAxisPauli n) = 0 := by
  simp [Matrix.trace_fin_two, realAxisPauli]

/-- `Tr (σ(n) σ(m)) = 2 n·m`. -/
theorem trace_realAxisPauli_mul (n m : RealAxis3) :
    Matrix.trace (realAxisPauli n * realAxisPauli m) =
      2 * Complex.ofReal (n.x * m.x + n.y * m.y + n.z * m.z) := by
  have hI := complex_I_sq'
  first
    | (simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, realAxisPauli]
       linear_combination (-2 * (n.y : ℂ) * (m.y : ℂ)) * hI)
    | (simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, realAxisPauli]
       linear_combination (-2 * (n.y : ℂ) * (m.y : ℂ)) * hI)
    | (simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, realAxisPauli]
       ring_nf
       simp [hI]
       ring)

/-- Holonomy trace of two rotated edges with real axes `n`, `m` and the same angle. -/
theorem realAxisRotation_trace_mul_adjoint (n m : RealAxis3) (θ : ℝ) :
    Matrix.trace (realAxisRotation n θ * Matrix.conjTranspose (realAxisRotation m θ)) =
      2 * (Complex.ofReal (Real.cos (θ / 2))) ^ 2 +
        2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
          Complex.ofReal (n.x * m.x + n.y * m.y + n.z * m.z) := by
  have h := trace_su2Rotation_mul_adjoint (realAxisPauli n) (realAxisPauli m)
    (realAxisPauli_hermitian m) θ
  rw [trace_realAxisPauli_mul, trace_realAxisPauli, trace_realAxisPauli] at h
  unfold realAxisRotation
  rw [h]
  ring

/-- A rotation times its adjoint has trace 2. -/
theorem realAxisRotation_trace_self (c : RealAxis3) (θ : ℝ) :
    Matrix.trace (realAxisRotation c θ * Matrix.conjTranspose (realAxisRotation c θ)) = 2 := by
  rw [realAxisRotation_unitary]
  simp [Matrix.trace_fin_two]

/-- Difference of the holonomy traces of a pair of rotated edges and of the control:
`-2 sin²(θ/2) (1 - n·m)`. -/
theorem realAxisRotation_pair_trace_sub_control (n m c : RealAxis3) (θ : ℝ) :
    Matrix.trace (realAxisRotation n θ * Matrix.conjTranspose (realAxisRotation m θ)) -
        Matrix.trace (realAxisRotation c θ * Matrix.conjTranspose (realAxisRotation c θ)) =
      -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (n.x * m.x + n.y * m.y + n.z * m.z)) := by
  rw [realAxisRotation_trace_mul_adjoint, realAxisRotation_trace_self]
  have hcs : (Complex.ofReal (Real.cos (θ / 2))) ^ 2 +
      (Complex.ofReal (Real.sin (θ / 2))) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination 2 * hcs

end EvgenyTheorem
