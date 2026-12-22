import Rows

open Matrix

section
variable {L U : Type} (A : Matrix L U ℝ)
variable (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
variable (hz : ∀ x : Fin 3 → L, ∀ y : Fin 3 → U, (A.submatrix x y).det = 0)

include hz in
theorem row_of_identity_pivot {x y : L} {i j : U}
    (hxi : A x i = 1) (hxj : A x j = 0) (hyi : A y i = 0) (hyj : A y j = 1)
    (z : L) (k : U) :
    A z k = A z i * A x k + A z j * A y k := by
  have hp : A x i * A y j - A x j * A y i ≠ 0 := by norm_num [hxi,hxj,hyi,hyj]
  simpa [hxi,hxj,hyi,hyj] using entry_from_two_columns A hz hp z k

include hz in
theorem row_of_triangular_pivot {x y : L} {i j : U}
    (hxi : A x i = 1) (hxj : A x j = 0) (hyi : A y i = 1) (hyj : A y j = 1)
    (z : L) (k : U) :
    A z k = (A z i - A z j) * A x k + A z j * A y k := by
  have hp : A x i * A y j - A x j * A y i ≠ 0 := by norm_num [hxi,hxj,hyi,hyj]
  simpa [hxi,hxj,hyi,hyj] using entry_from_two_columns A hz hp z k

include h01 in
theorem exists_nonzero_minor_of_two_rows {x y : L}
    (hne : ∃ i, A x i ≠ A y i)
    (hx : ∃ i, A x i = 1) (hy : ∃ j, A y j = 1) :
    ∃ i j, A x i * A y j - A x j * A y i ≠ 0 := by
  obtain ⟨i,hi⟩ := hne
  rcases h01 x i with hx0|hx1 <;> rcases h01 y i with hy0|hy1
  · exact (hi (hx0.trans hy0.symm)).elim
  · obtain ⟨j,hj⟩ := hx
    exact ⟨i,j,by norm_num [hx0,hy1,hj]⟩
  · obtain ⟨j,hj⟩ := hy
    exact ⟨i,j,by norm_num [hx1,hy0,hj]⟩
  · exact (hi (hx1.trans hy1.symm)).elim

end

/-- All nonzero rows occur among a specified pair. -/
def TwoNonzeroRows {L U : Type} (A : Matrix L U ℝ) : Prop :=
  ∃ x y : L, ∀ z : L, (∀ j, A z j = 0) ∨ (∀ j, A z j = A x j) ∨ (∀ j, A z j = A y j)

theorem twoRows_identity_pivot {L U : Type} (A : Matrix L U ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hz : ∀ x : Fin 3 → L, ∀ y : Fin 3 → U, (A.submatrix x y).det = 0)
    {x y : L} {i j : U}
    (hxi : A x i = 1) (hxj : A x j = 0) (hyi : A y i = 0) (hyj : A y j = 1) :
    TwoNonzeroRows A ∨ TwoNonzeroRows A.transpose := by
  classical
  have hf := row_of_identity_pivot A hz hxi hxj hyi hyj
  by_cases hp : ∃ z, A z i = 1 ∧ A z j = 1
  · obtain ⟨z,hzi,hzj⟩ := hp
    refine Or.inr ⟨i,j,?_⟩
    intro k
    have hnot : ¬ (A x k = 1 ∧ A y k = 1) := by
      rintro ⟨hx,hy⟩
      have h := hf z k
      rcases h01 z k with h₀|h₀ <;> norm_num [hzi,hzj,hx,hy,h₀] at h
    rcases h01 x k with hx|hx <;> rcases h01 y k with hy|hy
    · exact Or.inl (fun w => by change A w k = 0; simp [hf w k,hx,hy])
    · exact Or.inr (Or.inr (fun w => by change A w k = A w j; simp [hf w k,hx,hy]))
    · exact Or.inr (Or.inl (fun w => by change A w k = A w i; simp [hf w k,hx,hy]))
    · exact (hnot ⟨hx,hy⟩).elim
  · refine Or.inl ⟨x,y,?_⟩
    intro z
    rcases h01 z i with hi|hi <;> rcases h01 z j with hj|hj
    · exact Or.inl (fun k => by simp [hf z k,hi,hj])
    · exact Or.inr (Or.inr (fun k => by simp [hf z k,hi,hj]))
    · exact Or.inr (Or.inl (fun k => by simp [hf z k,hi,hj]))
    · exact (hp ⟨z,hi,hj⟩).elim

theorem twoRows_triangular_pivot {L U : Type} (A : Matrix L U ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hz : ∀ x : Fin 3 → L, ∀ y : Fin 3 → U, (A.submatrix x y).det = 0)
    {x y : L} {i j : U}
    (hxi : A x i = 1) (hxj : A x j = 0) (hyi : A y i = 1) (hyj : A y j = 1) :
    TwoNonzeroRows A ∨ TwoNonzeroRows A.transpose := by
  classical
  have hf := row_of_triangular_pivot A hz hxi hxj hyi hyj
  by_cases hp : ∃ z, A z i = 0 ∧ A z j = 1
  · obtain ⟨z,hzi,hzj⟩ := hp
    refine Or.inr ⟨i,j,?_⟩
    intro k
    have hnot : ¬ (A x k = 1 ∧ A y k = 0) := by
      rintro ⟨hx,hy⟩
      have h := hf z k
      rcases h01 z k with h₀|h₀ <;> norm_num [hzi,hzj,hx,hy,h₀] at h
    rcases h01 x k with hx|hx <;> rcases h01 y k with hy|hy
    · exact Or.inl (fun w => by change A w k = 0; simp [hf w k,hx,hy])
    · exact Or.inr (Or.inr (fun w => by change A w k = A w j; simp [hf w k,hx,hy]))
    · exact (hnot ⟨hx,hy⟩).elim
    · exact Or.inr (Or.inl (fun w => by change A w k = A w i; rw [hf w k,hx,hy]; ring))
  · refine Or.inl ⟨x,y,?_⟩
    intro z
    rcases h01 z i with hi|hi <;> rcases h01 z j with hj|hj
    · exact Or.inl (fun k => by simp [hf z k,hi,hj])
    · exact (hp ⟨z,hi,hj⟩).elim
    · exact Or.inr (Or.inl (fun k => by simp [hf z k,hi,hj]))
    · exact Or.inr (Or.inr (fun k => by simp [hf z k,hi,hj]))

theorem twoRows_of_two_minor {L U : Type} (A : Matrix L U ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hz : ∀ x : Fin 3 → L, ∀ y : Fin 3 → U, (A.submatrix x y).det = 0)
    {x y : L} {i j : U} (hp : A x i * A y j - A x j * A y i ≠ 0) :
    TwoNonzeroRows A ∨ TwoNonzeroRows A.transpose := by
  rcases h01 x i with h1|h1 <;> rcases h01 x j with h2|h2 <;>
    rcases h01 y i with h3|h3 <;> rcases h01 y j with h4|h4
  all_goals
    first
    | exact twoRows_identity_pivot A h01 hz h2 h1 h4 h3
    | exact twoRows_identity_pivot A h01 hz h1 h2 h3 h4
    | exact twoRows_triangular_pivot A h01 hz h2 h1 h4 h3
    | exact twoRows_triangular_pivot A h01 hz h1 h2 h3 h4
    | exact twoRows_triangular_pivot A h01 hz h4 h3 h2 h1
    | exact twoRows_triangular_pivot A h01 hz h3 h4 h1 h2
    | exact False.elim (hp (by norm_num [h1,h2,h3,h4]))

theorem twoRows_of_minors {L U : Type} [Nonempty L] (A : Matrix L U ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hz : ∀ x : Fin 3 → L, ∀ y : Fin 3 → U, (A.submatrix x y).det = 0) :
    TwoNonzeroRows A ∨ TwoNonzeroRows A.transpose := by
  classical
  by_cases hp : ∃ (x y : L) (i j : U), A x i * A y j - A x j * A y i ≠ 0
  · obtain ⟨x,y,i,j,hn⟩ := hp
    exact twoRows_of_two_minor A h01 hz hn
  by_cases hx : ∃ (x : L) (i : U), A x i = 1
  · obtain ⟨x,i,hi⟩ := hx
    refine Or.inl ⟨x,x,fun z => ?_⟩
    by_cases hz' : ∃ j, A z j = 1
    · refine Or.inr (Or.inl ?_)
      intro j
      by_contra hne
      obtain ⟨a,b,h⟩ := exists_nonzero_minor_of_two_rows A h01 ⟨j,hne⟩ hz' ⟨i,hi⟩
      exact hp ⟨z,x,a,b,h⟩
    · exact Or.inl (fun j => (h01 z j).resolve_right (fun h => hz' ⟨j,h⟩))
  · obtain ⟨x⟩ : Nonempty L := inferInstance
    exact Or.inl ⟨x,x,fun z => Or.inl fun j => (h01 z j).resolve_right (fun h => hx ⟨z,j,h⟩)⟩
