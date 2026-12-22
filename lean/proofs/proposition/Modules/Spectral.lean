import Target

open Matrix Finset

variable {n : ℕ}

noncomputable def realAdj (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (adjacencyInt G).map (Int.castRingHom ℝ)

theorem realAdj_hermitian (G : SimpleGraph (Fin n)) : (realAdj G).IsHermitian := by
  classical
  ext i j
  change star (realAdj G j i) = realAdj G i j
  simp only [star_trivial]
  simp only [realAdj, Matrix.map_apply, adjacencyInt, Int.coe_castRingHom]
  by_cases hi : G.Adj i j
  · simp [hi, hi.symm]
  · have hj : ¬ G.Adj j i := fun h => hi h.symm
    simp [hi,hj]

theorem realAdj_charpoly {G H : SimpleGraph (Fin n)} (h : AreCospectral G H) :
    (realAdj G).charpoly = (realAdj H).charpoly := by
  unfold realAdj
  rw [Matrix.charpoly_map, Matrix.charpoly_map]
  exact congrArg (Polynomial.map (Int.castRingHom ℝ)) h

theorem realAdj_rank {G H : SimpleGraph (Fin n)} (h : AreCospectral G H) :
    (realAdj G).rank = (realAdj H).rank := by
  classical
  have he := (realAdj_hermitian G).eigenvalues_eq_eigenvalues_iff (realAdj_hermitian H)
  rw [(realAdj_hermitian G).rank_eq_card_non_zero_eigs,
    (realAdj_hermitian H).rank_eq_card_non_zero_eigs, he.mpr (realAdj_charpoly h)]

theorem realAdj_pow_trace_eq_sum (G : SimpleGraph (Fin n)) (k : ℕ) :
    ((realAdj G) ^ k).trace = ∑ i, (realAdj_hermitian G).eigenvalues i ^ k := by
  classical
  let h := realAdj_hermitian G
  calc
    ((realAdj G) ^ k).trace =
        ((((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) h.eigenvectorUnitary)
          (diagonal (RCLike.ofReal ∘ h.eigenvalues))) ^ k).trace := by
      rw [← h.spectral_theorem]
    _ = _ := by
      rw [← map_pow, diagonal_pow]
      rw [Unitary.conjStarAlgAut_apply]
      change ((↑h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * diagonal ((fun i => h.eigenvalues i ^ k)) *
        star (↑h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)).trace = _
      rw [trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
      exact trace_diagonal _

theorem realAdj_pow_trace {G H : SimpleGraph (Fin n)} (h : AreCospectral G H) (k : ℕ) :
    ((realAdj G) ^ k).trace = ((realAdj H) ^ k).trace := by
  rw [realAdj_pow_trace_eq_sum,realAdj_pow_trace_eq_sum,
    ((realAdj_hermitian G).eigenvalues_eq_eigenvalues_iff (realAdj_hermitian H)).mpr
      (realAdj_charpoly h)]

theorem realAdj_eq_adjMatrix (G : SimpleGraph (Fin n)) :
    realAdj G = @SimpleGraph.adjMatrix ℝ (Fin n) G (Classical.decRel G.Adj) _ _ := by
  classical
  ext i j
  by_cases hij : G.Adj i j <;> simp [realAdj,adjacencyInt,SimpleGraph.adjMatrix,hij]
