import EvgenyTheorem.SU2

/-!
# General real SU(2) axes

This module introduces arbitrary unit axes in R^3 independently of the
existing discrete `Axis := Fin 3` model.

The matrix convention is

  sigma(n) = [[z, x - I*y], [x + I*y, -z]]

for a real unit vector n = (x,y,z).

The original one-flux-edge operator and its canonical sorted-endpoint
orientation are intentionally left unchanged.

This is the exact algebraic foundation for subsequent generalizations:
1. arbitrary real axes in the existing one-edge model;
2. an independently defined oriented three-edge-per-face model;
3. exact trace and recurrence identities for those models.

Numerically reconstructed CSV coefficients are not used as formal proof
certificates.
-/

namespace EvgenyTheorem

/-- A unit vector in real three-dimensional space. -/
structure RealAxis3 where
  x : ℝ
  y : ℝ
  z : ℝ
  norm_sq : x ^ 2 + y ^ 2 + z ^ 2 = 1

/-- Pauli matrix in the direction of an arbitrary real unit axis. -/
def realAxisPauli (n : RealAxis3) : Matrix C2 C2 ℂ :=
  !![Complex.ofReal n.z,
     Complex.ofReal n.x - Complex.I * Complex.ofReal n.y;
     Complex.ofReal n.x + Complex.I * Complex.ofReal n.y,
     -Complex.ofReal n.z]

/-- The Pauli matrix associated with a real axis is Hermitian. -/
theorem realAxisPauli_hermitian (n : RealAxis3) :
    Matrix.conjTranspose (realAxisPauli n) = realAxisPauli n := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [realAxisPauli, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    <;> ring

/-- The square of the Pauli matrix of a unit real axis is the identity. -/
theorem realAxisPauli_sq (n : RealAxis3) :
    realAxisPauli n * realAxisPauli n = 1 := by
  have hnorm :
      (Complex.ofReal n.x) ^ 2 +
      (Complex.ofReal n.y) ^ 2 +
      (Complex.ofReal n.z) ^ 2 = (1 : ℂ) := by
    exact_mod_cast n.norm_sq
  have hI : Complex.I ^ 2 = -1 := by
    rw [pow_two, Complex.I_mul_I]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [realAxisPauli, Matrix.mul_apply, Fin.sum_univ_two]
    <;> ring_nf
    <;> simp [pow_two, hI]
    <;> linear_combination hnorm

/-- SU(2) rotation about an arbitrary real unit axis. -/
noncomputable def realAxisRotation (n : RealAxis3) (θ : ℝ) :
    Matrix C2 C2 ℂ :=
  su2Rotation (realAxisPauli n) θ

/-- Reversing the angle gives the inverse rotation for every real unit axis. -/
theorem realAxisRotation_inverse (n : RealAxis3) (θ : ℝ) :
    realAxisRotation n θ * realAxisRotation n (-θ) = 1 := by
  simpa [realAxisRotation] using
    (su2Rotation_inverse (realAxisPauli n) (realAxisPauli_sq n) θ)

end EvgenyTheorem
