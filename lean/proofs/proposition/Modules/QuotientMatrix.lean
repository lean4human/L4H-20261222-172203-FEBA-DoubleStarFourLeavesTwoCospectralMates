import Spectral

open Matrix Finset

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]

/-- The zero-one matrix of membership in the fibres of a finite map. -/
def fibreMatrix (t : V → W) : Matrix V W ℝ := fun i a => if t i = a then 1 else 0

def fibreSizes (t : V → W) : W → ℝ := fun a => Fintype.card {i // t i = a}

omit [Fintype V] in
theorem fibreMatrix_mul {t : V → W} (B : Matrix W W ℝ) :
    fibreMatrix t * B * (fibreMatrix t).transpose = B.submatrix t t := by
  classical
  have h₁ (i : V) (a : W) : (fibreMatrix t * B) i a = B (t i) a := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (t i)]
    · simp [fibreMatrix]
    · intro b _ hb
      simp [fibreMatrix,Ne.symm hb]
    · simp
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (t j)]
  · simp [fibreMatrix,h₁]
  · intro a _ ha
    simp [fibreMatrix,Ne.symm ha]
  · simp

omit [Fintype W] in
theorem fibreMatrix_gram (t : V → W) :
    (fibreMatrix t).transpose * fibreMatrix t = diagonal (fibreSizes t) := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq]
    simp only [Matrix.transpose_apply,fibreMatrix]
    simp only [ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter]
    simp [fibreSizes,Fintype.card_subtype,Finset.filter_filter]
  · rw [Matrix.diagonal_apply_ne _ hab]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Matrix.transpose_apply,fibreMatrix]
    by_cases hi : t i = a
    · simp [hi,hab]
    · simp [hi]

theorem triple_matrix_pow {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (L : Matrix X Y ℝ) (M : Matrix Y Y ℝ) (R : Matrix Y X ℝ) (d : ℕ) :
    (L * M * R) ^ (d+1) = L * ((M * (R * L)) ^ d * M) * R := by
  induction d with
  | zero => simp
  | succ d hd =>
    rw [pow_succ,hd,pow_succ]
    simp only [Matrix.mul_assoc]

theorem fibre_trace_pow [DecidableEq V] (t : V → W) (B : Matrix W W ℝ) (d : ℕ) :
    ((B.submatrix t t) ^ (d+1)).trace = ((B * diagonal (fibreSizes t)) ^ (d+1)).trace := by
  rw [← fibreMatrix_mul B,triple_matrix_pow]
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,fibreMatrix_gram,Matrix.trace_mul_comm,
      Matrix.mul_assoc,← pow_succ]
