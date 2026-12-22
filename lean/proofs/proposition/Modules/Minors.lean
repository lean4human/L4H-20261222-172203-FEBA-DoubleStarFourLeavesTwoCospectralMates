import Bipartition

open Matrix SimpleGraph

variable {n : ℕ}

theorem realAdj_apply (G : SimpleGraph (Fin n)) (i j : Fin n) [DecidableRel G.Adj] :
    realAdj G i j = if G.Adj i j then 1 else 0 := by
  by_cases h : G.Adj i j <;> simp [realAdj,adjacencyInt,h]

theorem realAdj_symm (G : SimpleGraph (Fin n)) (i j : Fin n) :
    realAdj G i j = realAdj G j i := by
  have h := congrFun (congrFun (realAdj_hermitian G) i) j
  exact h.symm

def doublePart (a : ℕ) {b : ℕ} (u : Fin (a+b+2)) : Fin 4 :=
  if u.val = 0 then 0 else if u.val = 1 then 1 else if u.val < a+2 then 2 else 3

def partLink (i j : Fin 4) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
  (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
  (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1)

theorem doubleStar_adj_part {a b : ℕ} (u v : Fin (a+b+2)) :
    (doubleStar a b).Adj u v ↔ partLink (doublePart a u) (doublePart a v) := by
  have hab : (u = v) ↔ u.val = v.val := ⟨congrArg Fin.val,Fin.ext⟩
  simp only [doubleStar,fromRel_adj,ne_eq,hab,doublePart,partLink]
  repeat' first | split
  all_goals
    simp only [show (0 : Fin 4).val = 0 by rfl,
      show (1 : Fin 4).val = 1 by rfl,show (2 : Fin 4).val = 2 by rfl,
      show (3 : Fin 4).val = 3 by rfl] at *
    norm_num at *
    simp only [Fin.ext_iff,Fin.val_zero] at *
    omega

theorem doubleStar_rank_le (a b : ℕ) : (realAdj (doubleStar a b)).rank ≤ 4 := by
  classical
  let C : Matrix (Fin (a+b+2)) (Fin 4) ℝ := fun u i => if doublePart a u = i then 1 else 0
  let D : Matrix (Fin 4) (Fin (a+b+2)) ℝ := fun i v => if partLink i (doublePart a v) then 1 else 0
  have h : realAdj (doubleStar a b) = C * D := by
    ext i j
    rw [realAdj_apply,doubleStar_adj_part,Matrix.mul_apply]
    simp only [C,D]
    rw [Finset.sum_eq_single (doublePart a i)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  rw [h]
  exact le_trans (rank_mul_le_left C D) (by simpa using rank_le_card_width C)

theorem offDiagonal_minor_zero {k : ℕ} {G : SimpleGraph (Fin (4+k+2))}
    (h : AreCospectral G (doubleStar 4 k))
    (c : Fin (4+k+2) → Bool) (hc : ∀ i j, G.Adj i j → c i ≠ c j)
    (a b : Fin 3 → Fin (4+k+2))
    (ha : ∀ i, c (a i) = false) (hb : ∀ i, c (b i) = true) :
    (Matrix.submatrix (realAdj G) a b).det = 0 := by
  classical
  let B := Matrix.submatrix (realAdj G) a b
  let e := Sum.elim a b
  let A := Matrix.submatrix (realAdj G) e e
  have he : A = fromBlocks 0 B B.transpose 0 := by
    ext (i|i) (j|j)
    · change realAdj G (a i) (a j) = 0
      rw [realAdj_apply,ite_eq_right]
      intro hadj
      exact hc _ _ hadj ((ha i).trans (ha j).symm)
    · rfl
    · exact realAdj_symm G (b i) (a j)
    · change realAdj G (b i) (b j) = 0
      rw [realAdj_apply,ite_eq_right]
      intro hadj
      exact hc _ _ hadj ((hb i).trans (hb j).symm)
  by_contra hn
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hn
  have hv : IsUnit B.transpose.det := by rwa [det_transpose]
  let C : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
    fromBlocks 0 (B.transpose)⁻¹ B⁻¹ 0
  have hAC : A * C = 1 := by
    rw [he]
    simp [C,fromBlocks_multiply,Matrix.mul_nonsing_inv _ hu,Matrix.mul_nonsing_inv _ hv,
      Matrix.fromBlocks_one]
  have hdet := congrArg Matrix.det hAC
  rw [Matrix.det_mul,Matrix.det_one] at hdet
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr (fun hn => by simp [hn] at hdet))
  have h6 := Matrix.rank_of_isUnit A hunit
  have hle := (rank_submatrix_le (realAdj G) e e).trans
    (le_of_eq (realAdj_rank h) |>.trans (doubleStar_rank_le 4 k))
  change A.rank ≤ 4 at hle
  rw [h6,Fintype.card_sum,Fintype.card_fin] at hle
  omega
