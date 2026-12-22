import Minors

open Matrix

/-- The rows of a zero-one matrix with vanishing three-by-three minors are
determined by their entries in two columns where a two-by-two minor is nonzero. -/
theorem entry_from_two_columns {L U : Type} (A : Matrix L U ℝ)
    (hz : ∀ x : Fin 3 → L, ∀ y : Fin 3 → U, (A.submatrix x y).det = 0)
    {x y : L} {i j : U} (_hp : A x i * A y j - A x j * A y i ≠ 0)
    (z : L) (k : U) :
    (A x i * A y j - A x j * A y i) * A z k =
      (A z i * A y j - A z j * A y i) * A x k +
      (A x i * A z j - A x j * A z i) * A y k := by
  have h := hz ![x,y,z] ![i,j,k]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at h
  linarith only [h]
