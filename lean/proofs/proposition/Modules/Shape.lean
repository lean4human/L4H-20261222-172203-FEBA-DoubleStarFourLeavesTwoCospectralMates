import Patterns
import QuotientMatrix

open Matrix SimpleGraph Finset

variable {n : ℕ}

/-- Indices zero and one are the two nonzero row types.
The next three are the columns adjacent to the first, second or both row types.
Index five is reserved for isolated vertices. -/
def shapeLink (i j : Fin 6) : Prop :=
  (i = 0 ∧ (j = 2 ∨ j = 4)) ∨ (i = 1 ∧ (j = 3 ∨ j = 4)) ∨
  (j = 0 ∧ (i = 2 ∨ i = 4)) ∨ (j = 1 ∧ (i = 3 ∨ i = 4))

instance (i j : Fin 6) : Decidable (shapeLink i j) := by unfold shapeLink; infer_instance

def shapeMatrix : Matrix (Fin 6) (Fin 6) ℝ := fun i j => if shapeLink i j then 1 else 0

abbrev Left (c : Fin n → Bool) := {v : Fin n // c v = false}
abbrev Right (c : Fin n → Bool) := {v : Fin n // c v = true}

noncomputable def edgeBlock (G : SimpleGraph (Fin n)) (c : Fin n → Bool) :
    Matrix (Left c) (Right c) ℝ := fun i j => realAdj G i.val j.val

theorem edgeBlock_01 (G : SimpleGraph (Fin n)) (c : Fin n → Bool) (i : Left c) (j : Right c) :
    edgeBlock G c i j = 0 ∨ edgeBlock G c i j = 1 := by
  classical
  change realAdj G i.val j.val = 0 ∨ realAdj G i.val j.val = 1
  rw [realAdj_apply]
  split <;> simp

theorem edgeBlock_minor {k : ℕ} {G : SimpleGraph (Fin (4+k+2))}
    (h : AreCospectral G (doubleStar 4 k)) (c : Fin (4+k+2) → Bool)
    (hc : ∀ i j, G.Adj i j → c i ≠ c j)
    (a : Fin 3 → Left c) (b : Fin 3 → Right c) :
    ((edgeBlock G c).submatrix a b).det = 0 :=
  offDiagonal_minor_zero h c hc (fun i => (a i).val) (fun i => (b i).val)
    (fun i => (a i).property) (fun i => (b i).property)

theorem edgeBlock_flip (G : SimpleGraph (Fin n)) (c : Fin n → Bool) :
    TwoNonzeroRows (edgeBlock G c).transpose → TwoNonzeroRows (edgeBlock G (fun i => !c i)) := by
  let left (i : Left (fun j => !c j)) : Right c :=
    ⟨i.val,by have hi := i.property; simpa using hi⟩
  let right (i : Right (fun j => !c j)) : Left c :=
    ⟨i.val,by have hi := i.property; simpa using hi⟩
  have hflip (i : Left (fun i => !c i)) (j : Right (fun i => !c i)) :
      edgeBlock G (fun i => !c i) i j = (edgeBlock G c).transpose (left i) (right j) :=
    realAdj_symm G _ _
  rintro ⟨x,y,hxy⟩
  let x' : Left (fun i => !c i) := ⟨x.val,by simp [x.property]⟩
  let y' : Left (fun i => !c i) := ⟨y.val,by simp [y.property]⟩
  refine ⟨x', y', fun z => ?_⟩
  rcases hxy (left z) with h|h|h
  · exact Or.inl (fun j => (hflip z j).trans (h (right j)))
  · exact Or.inr (Or.inl (fun j => (hflip z j).trans ((h (right j)).trans (hflip x' j).symm)))
  · exact Or.inr (Or.inr (fun j => (hflip z j).trans ((h (right j)).trans (hflip y' j).symm)))

theorem twoRows_colour {k : ℕ} {G : SimpleGraph (Fin (4+k+2))}
    (h : AreCospectral G (doubleStar 4 k))
    (hne : ∃ u v, G.Adj u v) :
    ∃ c : Fin (4+k+2) → Bool,
      (∀ i j, G.Adj i j → c i ≠ c j) ∧ TwoNonzeroRows (edgeBlock G c) := by
  obtain ⟨c,hc⟩ := colouring_of_even_closed (closed_even_of_cospectral h)
  obtain ⟨u,v,huv⟩ := hne
  have hl : Nonempty (Left c) := by
    cases hu : c u
    · exact ⟨⟨u,hu⟩⟩
    · refine ⟨⟨v,?_⟩⟩
      have he := hc u v huv
      cases hv : c v <;> simp_all
  rcases twoRows_of_minors (edgeBlock G c) (edgeBlock_01 G c) (edgeBlock_minor h c hc) with hs|hs
  · exact ⟨c,hc,hs⟩
  · exact ⟨fun i => !c i,fun i j hij heq => hc i j hij (by cases hi : c i <;> cases hj : c j <;> simp_all),
      edgeBlock_flip G c hs⟩

noncomputable def rowLabel {L U : Type} (A : Matrix L U ℝ) (x : L) (z : L) : Fin 6 := by
  classical
  exact if ∀ j, A z j = 0 then 5 else if ∀ j, A z j = A x j then 0 else 1

noncomputable def colLabel {L U : Type} (A : Matrix L U ℝ) (x y : L) (j : U) : Fin 6 :=
  if A x j = 1 then if A y j = 1 then 4 else 2 else if A y j = 1 then 3 else 5

theorem rowLabel_domain {L U : Type} (A : Matrix L U ℝ) (x z : L) :
    rowLabel A x z = 0 ∨ rowLabel A x z = 1 ∨ rowLabel A x z = 5 := by
  unfold rowLabel
  repeat' first | split
  all_goals decide

theorem colLabel_domain {L U : Type} (A : Matrix L U ℝ) (x y : L) (j : U) :
    colLabel A x y j = 2 ∨ colLabel A x y j = 3 ∨ colLabel A x y j = 4 ∨ colLabel A x y j = 5 := by
  unfold colLabel
  repeat' first | split
  all_goals decide

theorem label_cross {L U : Type} (A : Matrix L U ℝ) (x y : L)
    (hrow : ∀ z : L, (∀ j, A z j = 0) ∨ (∀ j, A z j = A x j) ∨ (∀ j, A z j = A y j))
    (z : L) (j : U) :
    A z j = 1 ↔ shapeLink (rowLabel A x z) (colLabel A x y j) := by
  unfold rowLabel
  split
  · rename_i hz
    have he : A z j = 0 := hz j
    rw [he]
    unfold colLabel
    repeat' first | split
    all_goals exact iff_of_false (by norm_num) (by decide)
  · rename_i hz
    split
    · rename_i hx
      rw [hx j]
      unfold colLabel
      repeat' first | split
      all_goals first | exact iff_of_true (by assumption) (by decide) |
        exact iff_of_false (by assumption) (by decide)
    · rename_i hnx
      have hy := (hrow z).resolve_left hz |>.resolve_left hnx
      rw [hy j]
      unfold colLabel
      repeat' first | split
      all_goals first | exact iff_of_true (by assumption) (by decide) |
        exact iff_of_false (by assumption) (by decide)

theorem label_same_row (i j : Fin 6)
    (hi : i = 0 ∨ i = 1 ∨ i = 5) (hj : j = 0 ∨ j = 1 ∨ j = 5) : ¬ shapeLink i j := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> decide

theorem label_same_col (i j : Fin 6)
    (hi : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) (hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) :
    ¬ shapeLink i j := by
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;> decide

theorem shapeLink_symm (i j : Fin 6) : shapeLink i j ↔ shapeLink j i := by
  unfold shapeLink
  tauto

theorem shape_of_twoRows {G : SimpleGraph (Fin n)} {c : Fin n → Bool}
    (hc : ∀ i j, G.Adj i j → c i ≠ c j) (hp : TwoNonzeroRows (edgeBlock G c)) :
    ∃ t : Fin n → Fin 6, ∀ i j, G.Adj i j ↔ shapeLink (t i) (t j) := by
  classical
  obtain ⟨x,y,hxy⟩ := hp
  let A := edgeBlock G c
  let t (v : Fin n) : Fin 6 :=
    if h : c v = false then rowLabel A x ⟨v,h⟩
    else colLabel A x y ⟨v,by cases h' : c v <;> simp_all⟩
  refine ⟨t,fun i j => ?_⟩
  have hi (v : Fin n) (hv : c v = false) : t v = rowLabel A x ⟨v,hv⟩ := by simp [t,hv]
  have hj (v : Fin n) (hv : c v = true) : t v = colLabel A x y ⟨v,hv⟩ := by simp [t,hv]
  have hcross (i j : Fin n) (hci : c i = false) (hcj : c j = true) :
      G.Adj i j ↔ shapeLink (t i) (t j) := by
    rw [hi i hci,hj j hcj,← label_cross A x y hxy]
    change _ ↔ realAdj G i j = 1
    rw [realAdj_apply]
    by_cases hij : G.Adj i j <;> simp [hij]
  cases hci : c i <;> cases hcj : c j
  · exact iff_of_false (fun h => hc i j h (hci.trans hcj.symm))
      (by rw [hi i hci,hi j hcj]; exact label_same_row _ _ (rowLabel_domain A x _) (rowLabel_domain A x _))
  · exact hcross i j hci hcj
  · rw [shapeLink_symm]
    exact ⟨fun h => (hcross j i hcj hci).mp h.symm,fun h => ((hcross j i hcj hci).mpr h).symm⟩
  · exact iff_of_false (fun h => hc i j h (hci.trans hcj.symm))
      (by rw [hj i hci,hj j hcj]; exact label_same_col _ _ (colLabel_domain A x y _) (colLabel_domain A x y _))
