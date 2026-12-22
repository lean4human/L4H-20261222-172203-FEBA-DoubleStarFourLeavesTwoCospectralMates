import Invariants
import Enumerate

open SimpleGraph

def mateLabel (v : Fin 40) : Fin 6 :=
  if v.val = 0 then 0 else if v.val = 1 then 1 else if v.val < 4 then 2
  else if v.val < 37 then 3 else if v.val < 39 then 4 else 5

def shapeGraph (t : Fin 40 → Fin 6) : SimpleGraph (Fin 40) where
  Adj i j := shapeLink (t i) (t j)
  symm := ⟨fun _ _ h => (shapeLink_symm _ _).mp h⟩
  loopless := ⟨by
    intro i
    have h : ∀ a : Fin 6, ¬ shapeLink a a := by decide
    exact h (t i)⟩

theorem mateLabel_sizes : shapeOrder mateLabel = shapeSizes 1 1 2 33 2 1 := by
  funext i
  rw [shapeOrder,Fintype.card_subtype]
  fin_cases i <;> decide

noncomputable def graph_iso_of_shape {G H : SimpleGraph (Fin 40)} (t u : Fin 40 → Fin 6)
    (ht : ∀ i j, G.Adj i j ↔ shapeLink (t i) (t j))
    (hu : ∀ i j, H.Adj i j ↔ shapeLink (u i) (u j))
    (hc : shapeOrder t = shapeOrder u) : G ≃g H := by
  let e (i : Fin 6) : {v // t v = i} ≃ {v // u v = i} :=
    Fintype.equivOfCardEq (congrFun hc i)
  let f := Equiv.ofFiberEquiv e
  have hf (v : Fin 40) : u (f v) = t v := by
    rw [Equiv.ofFiberEquiv_apply]
    exact ((e (t v)) ((Equiv.sigmaFiberEquiv t).symm v).snd).property
  exact ⟨f,fun {a b} => by rw [hu,hf,hf,ht]⟩

def graphForShape (w : Fin 6 → ℕ) : Fin 40 → Fin 6 := fun v =>
  if v.val < w 0 then 0
  else if v.val < w 0+w 1 then 1
  else if v.val < w 0+w 1+w 2 then 2
  else if v.val < w 0+w 1+w 2+w 3 then 3
  else if v.val < w 0+w 1+w 2+w 3+w 4 then 4 else 5

theorem graphForShape_sizes (w : Fin 6 → ℕ) (hw : w ∈ admittedShapes) :
    shapeOrder (graphForShape w) = w := by
  simp only [admittedShapes,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    funext i
    rw [shapeOrder,Fintype.card_subtype]
    fin_cases i <;> decide

def swapRows (i : Fin 6) : Fin 6 := ![1,0,3,2,4,5] i

theorem swapRows_link (i j : Fin 6) :
    shapeLink (swapRows i) (swapRows j) ↔ shapeLink i j := by
  fin_cases i <;> fin_cases j <;> decide

noncomputable def shapeGraph_swapped (w v : Fin 6 → ℕ) (hw : w ∈ admittedShapes)
    (hv : v ∈ admittedShapes) (hc : ∀ i, v i = w (swapRows i)) :
    shapeGraph (graphForShape w) ≃g shapeGraph (graphForShape v) := by
  let t := graphForShape w
  let u := graphForShape v
  let e : Equiv.Perm (Fin 6) :=
    ⟨swapRows,swapRows,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
  have he (i : Fin 6) : shapeOrder t i = shapeOrder u (e i) := by
    dsimp [t,u]
    rw [graphForShape_sizes w hw,graphForShape_sizes v hv,hc]
    change w i = w (swapRows (swapRows i))
    rw [show swapRows (swapRows i) = i from e.left_inv i]
  let F (i : Fin 6) : {x // t x = i} ≃ {x // u x = e i} :=
    Fintype.equivOfCardEq (he i)
  let f : Fin 40 ≃ Fin 40 := (Equiv.sigmaFiberEquiv t).symm.trans
    ((Equiv.sigmaCongr e F).trans (Equiv.sigmaFiberEquiv u))
  have hf (i : Fin 40) : u (f i) = swapRows (t i) := by
    exact (F (t i) ⟨i,rfl⟩).property
  exact ⟨f,fun {a b} => by
    change shapeLink (u (f a)) (u (f b)) ↔ shapeLink (t a) (t b)
    rw [hf,hf,swapRows_link]⟩

def AltGraph := shapeGraph mateLabel

noncomputable def doubleShape_iso :
    shapeGraph (graphForShape (shapeSizes 1 34 4 0 1 0)) ≃g (doubleStar 4 34) :=
  graph_iso_of_shape _ _ (fun _ _ => Iff.rfl) doubleLabel_adj (by
    rw [graphForShape_sizes _ (by simp [admittedShapes])]
    funext i
    exact (doubleLabel_sizes i).symm)

noncomputable def mateShape_iso :
    shapeGraph (graphForShape (shapeSizes 1 1 2 33 2 1)) ≃g AltGraph :=
  graph_iso_of_shape _ _ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (by
    rw [graphForShape_sizes _ (by simp [admittedShapes]),mateLabel_sizes])

def doubleLabelAlt (v : Fin 40) : Fin 6 :=
  ![4,0,1,2] (doublePart (b := 34) 4 v)

theorem doubleLabelAlt_adj (i j : Fin 40) :
    (doubleStar 4 34).Adj i j ↔ shapeLink (doubleLabelAlt i) (doubleLabelAlt j) := by
  rw [doubleStar_adj_part]
  change partLink (doublePart (b := 34) 4 i) (doublePart (b := 34) 4 j) ↔
    shapeLink (![4,0,1,2] (doublePart (b := 34) 4 i)) (![4,0,1,2] (doublePart (b := 34) 4 j))
  generalize doublePart (b := 34) 4 i = a
  generalize doublePart (b := 34) 4 j = b
  fin_cases a <;> fin_cases b <;> unfold partLink <;> decide

theorem doubleLabelAlt_sizes : shapeOrder doubleLabelAlt = shapeSizes 1 4 34 0 1 0 := by
  funext i
  rw [shapeOrder,Fintype.card_subtype]
  fin_cases i <;> decide

noncomputable def doubleShapeAlt_iso :
    shapeGraph (graphForShape (shapeSizes 1 4 34 0 1 0)) ≃g (doubleStar 4 34) :=
  graph_iso_of_shape _ _ (fun _ _ => Iff.rfl) doubleLabelAlt_adj (by
    rw [graphForShape_sizes _ (by simp [admittedShapes]),doubleLabelAlt_sizes])

theorem six_shapes (w : Fin 6 → ℕ) (hw : w ∈ admittedShapes) :
    Nonempty (shapeGraph (graphForShape w) ≃g (doubleStar 4 34)) ∨
      Nonempty (shapeGraph (graphForShape w) ≃g AltGraph) := by
  have h1 := shapeGraph_swapped (shapeSizes 1 1 33 2 2 1) (shapeSizes 1 1 2 33 2 1)
    (by simp [admittedShapes]) (by simp [admittedShapes])
    (by intro i; fin_cases i <;> rfl)
  have h2 := shapeGraph_swapped (shapeSizes 4 1 0 34 1 0) (shapeSizes 1 4 34 0 1 0)
    (by simp [admittedShapes]) (by simp [admittedShapes])
    (by intro i; fin_cases i <;> rfl)
  have h3 := shapeGraph_swapped (shapeSizes 34 1 0 4 1 0) (shapeSizes 1 34 4 0 1 0)
    (by simp [admittedShapes]) (by simp [admittedShapes])
    (by intro i; fin_cases i <;> rfl)
  simp only [admittedShapes,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨mateShape_iso⟩
  · exact Or.inr ⟨RelIso.trans h1 mateShape_iso⟩
  · exact Or.inl ⟨doubleShapeAlt_iso⟩
  · exact Or.inl ⟨RelIso.trans h2 doubleShapeAlt_iso⟩
  · exact Or.inl ⟨doubleShape_iso⟩
  · exact Or.inl ⟨RelIso.trans h3 doubleShape_iso⟩

theorem cospectral_classification {G : SimpleGraph (Fin 40)} (h : AreCospectral G (doubleStar 4 34)) :
    Nonempty (G ≃g doubleStar 4 34) ∨ Nonempty (G ≃g AltGraph) := by
  obtain ⟨t,ht⟩ := shape_of_cospectral h
  let w := shapeOrder t
  have hw : w ∈ admittedShapes :=
    shape_arithmetic w (shapeOrder_sum t) (shapeOrder_edges h t ht) (shapeOrder_minors h t ht)
  have hi : G ≃g shapeGraph (graphForShape w) := graph_iso_of_shape t _ ht (fun _ _ => Iff.rfl)
    (graphForShape_sizes w hw).symm
  rcases six_shapes w hw with a|b
  · exact Or.inl (a.map (fun j => RelIso.trans hi j))
  · exact Or.inr (b.map (fun j => RelIso.trans hi j))
