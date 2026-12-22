import Shape

open Matrix Finset

noncomputable def weightedShape (w : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  shapeMatrix * diagonal w

theorem weightedShape_apply (w : Fin 6 → ℝ) (i j : Fin 6) :
    weightedShape w i j = if shapeLink i j then w j else 0 := by
  classical
  simp [weightedShape, shapeMatrix, Matrix.mul_diagonal]

theorem shape_trace_two (w : Fin 6 → ℝ) :
    (weightedShape w ^ 2).trace =
      2 * (w 0 * (w 2 + w 4) + w 1 * (w 3 + w 4)) := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_six,weightedShape_apply,shapeLink]
  norm_num
  ring

theorem shape_trace_four (w : Fin 6 → ℝ) :
    (weightedShape w ^ 4).trace =
      2 * (w 0 * (w 2 + w 4) + w 1 * (w 3 + w 4))^2 -
        4 * (w 0 * w 1 * (w 2*w 3 + w 2*w 4 + w 3*w 4)) := by
  have h : weightedShape w ^ 4 = (weightedShape w * weightedShape w) *
      (weightedShape w * weightedShape w) := by noncomm_ring
  rw [h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fin.sum_univ_six,weightedShape_apply,shapeLink]
  norm_num
  ring

def shapeOrder (t : Fin 40 → Fin 6) (i : Fin 6) : ℕ :=
  Fintype.card {v // t v = i}

theorem shapeOrder_sum (t : Fin 40 → Fin 6) :
    shapeOrder t 0 + shapeOrder t 1 + shapeOrder t 2 + shapeOrder t 3 +
      shapeOrder t 4 + shapeOrder t 5 = 40 := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv t)
  simpa [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_six, shapeOrder] using h

theorem realAdj_submatrix {G : SimpleGraph (Fin 40)} (t : Fin 40 → Fin 6)
    (ht : ∀ i j, G.Adj i j ↔ shapeLink (t i) (t j)) :
    realAdj G = shapeMatrix.submatrix t t := by
  classical
  ext i j
  rw [realAdj_apply, Matrix.submatrix_apply]
  change (if G.Adj i j then (1 : ℝ) else 0) = if shapeLink (t i) (t j) then 1 else 0
  by_cases h : G.Adj i j
  · simp [h,(ht i j).mp h]
  · simp [h,mt (ht i j).mpr h]

def doubleLabel (v : Fin 40) : Fin 6 :=
  ![0,4,2,1] (doublePart (b := 34) 4 v)

theorem doubleLabel_adj (i j : Fin 40) :
    (doubleStar 4 34).Adj i j ↔ shapeLink (doubleLabel i) (doubleLabel j) := by
  rw [doubleStar_adj_part]
  change partLink (doublePart (b := 34) 4 i) (doublePart (b := 34) 4 j) ↔
    shapeLink (![0,4,2,1] (doublePart (b := 34) 4 i)) (![0,4,2,1] (doublePart (b := 34) 4 j))
  generalize doublePart (b := 34) 4 i = a
  generalize doublePart (b := 34) 4 j = b
  fin_cases a <;> fin_cases b <;> unfold partLink <;> decide

theorem doubleLabel_sizes : ∀ i, shapeOrder doubleLabel i = ![1,34,4,0,1,0] i := by
  intro i
  rw [shapeOrder,Fintype.card_subtype]
  fin_cases i <;> decide

theorem doubleStar_trace_two : (realAdj (doubleStar 4 34) ^ 2).trace = 78 := by
  rw [realAdj_submatrix doubleLabel doubleLabel_adj]
  change ((shapeMatrix.submatrix doubleLabel doubleLabel) ^ (1+1 : ℕ)).trace = _
  rw [fibre_trace_pow]
  change (weightedShape (fibreSizes doubleLabel) ^ 2).trace = _
  rw [shape_trace_two]
  have h (i : Fin 6) : fibreSizes doubleLabel i = ↑(![1,34,4,0,1,0] i : ℕ) :=
    congrArg (fun n : ℕ => (n : ℝ)) (doubleLabel_sizes i)
  simp only [h]
  norm_num

theorem doubleStar_trace_four : (realAdj (doubleStar 4 34) ^ 4).trace = 2498 := by
  rw [realAdj_submatrix doubleLabel doubleLabel_adj]
  change ((shapeMatrix.submatrix doubleLabel doubleLabel) ^ (3+1 : ℕ)).trace = _
  rw [fibre_trace_pow]
  change (weightedShape (fibreSizes doubleLabel) ^ 4).trace = _
  rw [shape_trace_four]
  have h (i : Fin 6) : fibreSizes doubleLabel i = ↑(![1,34,4,0,1,0] i : ℕ) :=
    congrArg (fun n : ℕ => (n : ℝ)) (doubleLabel_sizes i)
  simp only [h]
  norm_num

theorem edge_of_cospectral {G : SimpleGraph (Fin 40)} (h : AreCospectral G (doubleStar 4 34)) :
    ∃ i j, G.Adj i j := by
  classical
  by_contra! hn
  have hz : realAdj G = 0 := by ext i j; simp [realAdj_apply,hn i j]
  have he := realAdj_pow_trace h 2
  rw [doubleStar_trace_two,hz] at he
  norm_num at he

theorem shape_of_cospectral {G : SimpleGraph (Fin 40)} (h : AreCospectral G (doubleStar 4 34)) :
    ∃ t : Fin 40 → Fin 6, ∀ i j, G.Adj i j ↔ shapeLink (t i) (t j) := by
  obtain ⟨c,hc,hp⟩ := twoRows_colour (G := G) (k := 34) h (edge_of_cospectral h)
  exact shape_of_twoRows (G := G) (c := c) hc hp

theorem shapeOrder_edges {G : SimpleGraph (Fin 40)} (h : AreCospectral G (doubleStar 4 34))
    (t : Fin 40 → Fin 6) (ht : ∀ i j, G.Adj i j ↔ shapeLink (t i) (t j)) :
    shapeOrder t 0 * (shapeOrder t 2 + shapeOrder t 4) +
      shapeOrder t 1 * (shapeOrder t 3 + shapeOrder t 4) = 39 := by
  have h2 := realAdj_pow_trace h 2
  rw [doubleStar_trace_two,realAdj_submatrix t ht] at h2
  change ((shapeMatrix.submatrix t t) ^ (1+1 : ℕ)).trace = _ at h2
  rw [fibre_trace_pow] at h2
  change (weightedShape (fibreSizes t) ^ 2).trace = _ at h2
  rw [shape_trace_two] at h2
  have he : fibreSizes t 0 * (fibreSizes t 2 + fibreSizes t 4) +
      fibreSizes t 1 * (fibreSizes t 3 + fibreSizes t 4) = 39 := by linarith
  change (shapeOrder t 0 : ℝ) * ((shapeOrder t 2 : ℝ) + (shapeOrder t 4 : ℝ)) +
    (shapeOrder t 1 : ℝ) * ((shapeOrder t 3 : ℝ) + (shapeOrder t 4 : ℝ)) = 39 at he
  exact_mod_cast he

theorem shapeOrder_minors {G : SimpleGraph (Fin 40)} (h : AreCospectral G (doubleStar 4 34))
    (t : Fin 40 → Fin 6) (ht : ∀ i j, G.Adj i j ↔ shapeLink (t i) (t j)) :
    shapeOrder t 0 * shapeOrder t 1 * (shapeOrder t 2 * shapeOrder t 3 +
      shapeOrder t 2 * shapeOrder t 4 + shapeOrder t 3 * shapeOrder t 4) = 136 := by
  have h4 := realAdj_pow_trace h 4
  rw [doubleStar_trace_four,realAdj_submatrix t ht] at h4
  change ((shapeMatrix.submatrix t t) ^ (3+1 : ℕ)).trace = _ at h4
  rw [fibre_trace_pow] at h4
  change (weightedShape (fibreSizes t) ^ 4).trace = _ at h4
  rw [shape_trace_four] at h4
  have he := shapeOrder_edges h t ht
  have he' : fibreSizes t 0 * (fibreSizes t 2 + fibreSizes t 4) +
      fibreSizes t 1 * (fibreSizes t 3 + fibreSizes t 4) = 39 := by
    change (shapeOrder t 0 : ℝ) * ((shapeOrder t 2 : ℝ) + (shapeOrder t 4 : ℝ)) +
      (shapeOrder t 1 : ℝ) * ((shapeOrder t 3 : ℝ) + (shapeOrder t 4 : ℝ)) = 39
    exact_mod_cast he
  rw [he'] at h4
  have hm : fibreSizes t 0 * fibreSizes t 1 * (fibreSizes t 2 * fibreSizes t 3 +
      fibreSizes t 2 * fibreSizes t 4 + fibreSizes t 3 * fibreSizes t 4) = 136 := by linarith
  change (shapeOrder t 0 : ℝ) * shapeOrder t 1 * ((shapeOrder t 2 : ℝ) * shapeOrder t 3 +
    (shapeOrder t 2 : ℝ) * shapeOrder t 4 + (shapeOrder t 3 : ℝ) * shapeOrder t 4) = 136 at hm
  exact_mod_cast hm
