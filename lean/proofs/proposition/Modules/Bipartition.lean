import Spectral

open Matrix Finset
open SimpleGraph

variable {n : ℕ}

theorem doubleStar_colour {a b : ℕ} :
    ∃ c : Fin (a+b+2) → Bool, ∀ i j, (doubleStar a b).Adj i j → c i ≠ c j := by
  refine ⟨fun i => decide (i.val = 0 ∨ a+2 ≤ i.val),?_⟩
  intro i j hij
  rw [doubleStar,SimpleGraph.fromRel_adj] at hij
  rcases hij.2 with h|h <;> rcases h with h|h|h <;> rcases h with ⟨h1,h2⟩
  all_goals
    simp only [ne_eq,decide_eq_decide]; omega

theorem even_closed_of_colour {G : SimpleGraph (Fin n)} {c : Fin n → Bool}
    (hc : ∀ i j, G.Adj i j → c i ≠ c j) {i j : Fin n} (p : G.Walk i j) :
    p.length % 2 = if c i = c j then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have hne := hc u v h
    rw [Walk.length_cons]
    cases hi : c u <;> cases hj : c v <;> cases hk : c w <;> simp_all <;> omega

theorem closed_even_of_cospectral {k : ℕ} {G : SimpleGraph (Fin (4+k+2))}
    (h : AreCospectral G (doubleStar 4 k)) (v : Fin (4+k+2)) (p : G.Walk v v) :
    p.length % 2 = 0 := by
  classical
  by_contra hn
  obtain ⟨c,hc⟩ := doubleStar_colour (a := 4) (b := k)
  have hd : ∀ u : Fin (4+k+2), Fintype.card ↥({q : (doubleStar 4 k).Walk u u | q.length = p.length} : Set _) = 0 := by
    intro u
    have : IsEmpty ↥({q : (doubleStar 4 k).Walk u u | q.length = p.length} : Set _) :=
      ⟨fun q => hn (q.property ▸ (by simpa using even_closed_of_colour hc q.val))⟩
    exact Fintype.card_eq_zero
  have hz : ((realAdj (doubleStar 4 k)) ^ p.length).trace = 0 := by
    rw [realAdj_eq_adjMatrix]
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro u hu
    change ((SimpleGraph.adjMatrix ℝ (doubleStar 4 k)) ^ p.length) u u = 0
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk,hd]
    simp
  have he := realAdj_pow_trace h p.length
  rw [hz,realAdj_eq_adjMatrix] at he
  unfold Matrix.trace at he
  simp only [Matrix.diag_apply,SimpleGraph.adjMatrix_pow_apply_eq_card_walk] at he
  have hpos : 0 < (Fintype.card ↥({q : G.Walk v v | q.length = p.length} : Set _) : ℝ) := by
    have : Nonempty ↥({q : G.Walk v v | q.length = p.length} : Set _) := ⟨⟨p,rfl⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card ↥({q : G.Walk v v | q.length = p.length} : Set _) : ℝ) ≤
    ∑ i : Fin (4+k+2), (Fintype.card ↥({q : G.Walk i i | q.length = p.length} : Set _) : ℝ) :=
    single_le_sum (f := fun i => (Fintype.card ↥({q : G.Walk i i | q.length = p.length} : Set _) : ℝ))
      (fun i _ => Nat.cast_nonneg _) (mem_univ v)
  linarith

theorem colouring_of_even_closed {G : SimpleGraph (Fin n)}
    (he : ∀ v (p : G.Walk v v), p.length % 2 = 0) :
    ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  let root : G.ConnectedComponent → Fin n := fun q => Quot.out q
  have hr (u : Fin n) : G.Reachable (root (G.connectedComponentMk u)) u := by
    apply SimpleGraph.ConnectedComponent.eq.mp
    exact Quot.out_eq _
  let c (u : Fin n) : Bool := decide (∃ p : G.Walk (root (G.connectedComponentMk u)) u, p.length % 2 = 0)
  refine ⟨c,?_⟩
  intro u v huv
  have hroot : root (G.connectedComponentMk u) = root (G.connectedComponentMk v) :=
    congrArg root (SimpleGraph.ConnectedComponent.eq.mpr ⟨huv.toWalk⟩)
  obtain ⟨p⟩ := hr u
  let q := p.append huv.toWalk
  have hq : q.length = p.length+1 := by simp [q]
  have parity (w : Fin n) (p q : G.Walk (root (G.connectedComponentMk w)) w) :
      p.length % 2 = q.length % 2 := by
    have hh := he _ (p.append q.reverse)
    rw [Walk.length_append,Walk.length_reverse] at hh
    omega
  intro h
  have hpu : c u = decide (p.length % 2 = 0) := by
    unfold c
    congr 1
    apply propext
    constructor
    · rintro ⟨r,hr⟩
      rwa [parity u p r]
    · exact fun h => ⟨p,h⟩
  have cast_length {a b w : Fin n} (h : a = b) (p : G.Walk a w) :
      (h ▸ p : G.Walk b w).length = p.length := by subst b; rfl
  let q' : G.Walk (root (G.connectedComponentMk v)) v := hroot ▸ q
  have hq' : q'.length = q.length := cast_length hroot q
  have hpv : c v = decide (q'.length % 2 = 0) := by
    unfold c
    congr 1
    apply propext
    constructor
    · rintro ⟨r,hr⟩
      rwa [parity v q' r]
    · exact fun h => ⟨q',h⟩
  rw [hpu,hpv,decide_eq_decide,hq',hq] at h
  omega
