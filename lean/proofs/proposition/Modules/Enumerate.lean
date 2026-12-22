import Mathlib

def shapeSizes (r s a b c d : ℕ) : Fin 6 → ℕ := ![r,s,a,b,c,d]

def admittedShapes : List (Fin 6 → ℕ) :=
  [shapeSizes 1 1 2 33 2 1, shapeSizes 1 1 33 2 2 1,
   shapeSizes 1 4 34 0 1 0, shapeSizes 4 1 0 34 1 0,
   shapeSizes 1 34 4 0 1 0, shapeSizes 34 1 0 4 1 0]

def candidateShape (r s a c : ℕ) : Fin 6 → ℕ :=
  let b := (39 - (r*(a+c)+s*c))/s
  shapeSizes r s a b c (40-(r+s+a+b+c))

def arithmeticTest (r s a c : ℕ) : Bool :=
  let w := candidateShape r s a c
  decide (w 0+w 1+w 2+w 3+w 4+w 5 = 40 ∧
    w 0*(w 2+w 4)+w 1*(w 3+w 4)=39 ∧
    w 0*w 1*(w 2*w 3+w 2*w 4+w 3*w 4)=136)

def sizesCode (w : Fin 6 → ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (w 0,w 1,w 2,w 3,w 4,w 5)

def admittedCodes : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  admittedShapes.map sizesCode

theorem sizesCode_injective : Function.Injective sizesCode := by
  intro x y h
  funext i
  change (x 0,x 1,x 2,x 3,x 4,x 5) = (y 0,y 1,y 2,y 3,y 4,y 5) at h
  simp only [Prod.mk.injEq] at h
  fin_cases i <;> tauto

theorem code_admitted (w : Fin 6 → ℕ) (h : sizesCode w ∈ admittedCodes) :
    w ∈ admittedShapes := by
  obtain ⟨v,hv,he⟩ := List.mem_map.mp h
  rwa [sizesCode_injective he] at hv

def possibleRowSizes : List (ℕ × ℕ) :=
  [(1,1), (1,2), (1,4), (1,8), (1,17), (1,34), (2,1), (2,2), (2,4), (2,17), (2,34), (4,1), (4,2), (4,17), (4,34), (8,1), (8,17), (17,1), (17,2), (17,4), (17,8), (34,1), (34,2), (34,4)]

theorem scan_rows : ∀ (r s : Fin 41), r.val+s.val ≤ 40 → (r.val*s.val) ∣ 136 →
    (r.val,s.val) ∈ possibleRowSizes := by
  decide +kernel

theorem scan_1_1 : ∀ (a : Fin 40) (c : Fin 20),
    arithmeticTest 1 1 a.val c.val = true →
    sizesCode (candidateShape 1 1 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_1_2 : ∀ (a : Fin 40) (c : Fin 14),
    arithmeticTest 1 2 a.val c.val = true →
    sizesCode (candidateShape 1 2 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_1_4 : ∀ (a : Fin 40) (c : Fin 8),
    arithmeticTest 1 4 a.val c.val = true →
    sizesCode (candidateShape 1 4 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_1_8 : ∀ (a : Fin 40) (c : Fin 5),
    arithmeticTest 1 8 a.val c.val = true →
    sizesCode (candidateShape 1 8 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_1_17 : ∀ (a : Fin 40) (c : Fin 3),
    arithmeticTest 1 17 a.val c.val = true →
    sizesCode (candidateShape 1 17 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_1_34 : ∀ (a : Fin 40) (c : Fin 2),
    arithmeticTest 1 34 a.val c.val = true →
    sizesCode (candidateShape 1 34 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_2_1 : ∀ (a : Fin 20) (c : Fin 14),
    arithmeticTest 2 1 a.val c.val = true →
    sizesCode (candidateShape 2 1 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_2_2 : ∀ (a : Fin 20) (c : Fin 10),
    arithmeticTest 2 2 a.val c.val = true →
    sizesCode (candidateShape 2 2 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_2_4 : ∀ (a : Fin 20) (c : Fin 7),
    arithmeticTest 2 4 a.val c.val = true →
    sizesCode (candidateShape 2 4 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_2_17 : ∀ (a : Fin 20) (c : Fin 3),
    arithmeticTest 2 17 a.val c.val = true →
    sizesCode (candidateShape 2 17 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_2_34 : ∀ (a : Fin 20) (c : Fin 2),
    arithmeticTest 2 34 a.val c.val = true →
    sizesCode (candidateShape 2 34 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_4_1 : ∀ (a : Fin 10) (c : Fin 8),
    arithmeticTest 4 1 a.val c.val = true →
    sizesCode (candidateShape 4 1 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_4_2 : ∀ (a : Fin 10) (c : Fin 7),
    arithmeticTest 4 2 a.val c.val = true →
    sizesCode (candidateShape 4 2 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_4_17 : ∀ (a : Fin 10) (c : Fin 2),
    arithmeticTest 4 17 a.val c.val = true →
    sizesCode (candidateShape 4 17 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_4_34 : ∀ (a : Fin 10) (c : Fin 2),
    arithmeticTest 4 34 a.val c.val = true →
    sizesCode (candidateShape 4 34 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_8_1 : ∀ (a : Fin 5) (c : Fin 5),
    arithmeticTest 8 1 a.val c.val = true →
    sizesCode (candidateShape 8 1 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_8_17 : ∀ (a : Fin 5) (c : Fin 2),
    arithmeticTest 8 17 a.val c.val = true →
    sizesCode (candidateShape 8 17 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_17_1 : ∀ (a : Fin 3) (c : Fin 3),
    arithmeticTest 17 1 a.val c.val = true →
    sizesCode (candidateShape 17 1 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_17_2 : ∀ (a : Fin 3) (c : Fin 3),
    arithmeticTest 17 2 a.val c.val = true →
    sizesCode (candidateShape 17 2 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_17_4 : ∀ (a : Fin 3) (c : Fin 2),
    arithmeticTest 17 4 a.val c.val = true →
    sizesCode (candidateShape 17 4 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_17_8 : ∀ (a : Fin 3) (c : Fin 2),
    arithmeticTest 17 8 a.val c.val = true →
    sizesCode (candidateShape 17 8 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_34_1 : ∀ (a : Fin 2) (c : Fin 2),
    arithmeticTest 34 1 a.val c.val = true →
    sizesCode (candidateShape 34 1 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_34_2 : ∀ (a : Fin 2) (c : Fin 2),
    arithmeticTest 34 2 a.val c.val = true →
    sizesCode (candidateShape 34 2 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan_34_4 : ∀ (a : Fin 2) (c : Fin 2),
    arithmeticTest 34 4 a.val c.val = true →
    sizesCode (candidateShape 34 4 a.val c.val) ∈ admittedCodes := by
  decide +kernel

theorem scan34 (r s a c : ℕ) (h : (r,s) ∈ possibleRowSizes)
    (ha : a ≤ 39/r) (hc : c ≤ 39/(r+s))
    (ht : arithmeticTest r s a c = true) : candidateShape r s a c ∈ admittedShapes := by
  apply code_admitted
  simp only [possibleRowSizes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact scan_1_1 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_1_2 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_1_4 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_1_8 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_1_17 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_1_34 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_2_1 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_2_2 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_2_4 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_2_17 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_2_34 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_4_1 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_4_2 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_4_17 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_4_34 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_8_1 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_8_17 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_17_1 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_17_2 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_17_4 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_17_8 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_34_1 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_34_2 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht
  · exact scan_34_4 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ht

theorem shape_arithmetic (w : Fin 6 → ℕ)
    (h₀ : w 0+w 1+w 2+w 3+w 4+w 5 = 40)
    (h₂ : w 0*(w 2+w 4)+w 1*(w 3+w 4)=39)
    (h₄ : w 0*w 1*(w 2*w 3+w 2*w 4+w 3*w 4)=136) :
    w ∈ admittedShapes := by
  have hs : 0 < w 1 := by
    by_contra! h
    have hz : w 1 = 0 := by omega
    simp [hz] at h₄
  have hdiv : w 0*w 1 ∣ 136 := ⟨_,h₄.symm⟩
  let r : Fin 41 := ⟨w 0,by omega⟩
  let s : Fin 41 := ⟨w 1,by omega⟩
  have hb : (39 - (w 0*(w 2+w 4)+w 1*w 4))/w 1 = w 3 := by
    have hh : w 0*(w 2+w 4)+w 1*w 4+w 1*w 3 = 39 := by
      simp only [Nat.mul_add] at h₂ ⊢
      omega
    have hm : 39 - (w 0*(w 2+w 4)+w 1*w 4) = w 1*w 3 := by omega
    rw [hm,Nat.mul_comm,Nat.mul_div_cancel _ hs]
  have hc : candidateShape (w 0) (w 1) (w 2) (w 4) = w := by
    funext i
    have hd : 40-(w 0+w 1+w 2+w 3+w 4)=w 5 := by omega
    dsimp [candidateShape]
    rw [hb,hd]
    fin_cases i <;> rfl
  have he : w 0*w 2 + (w 0+w 1)*w 4 + w 1*w 3 = 39 := by
    rw [← h₂]
    ring
  have ha : w 2 ≤ 39 / w 0 := Nat.le_div_iff_mul_le (by
    by_contra! h
    have hz : w 0 = 0 := by omega
    simp [hz] at h₄) |>.mpr (by rw [Nat.mul_comm]; omega)
  have hc' : w 4 ≤ 39 / (w 0+w 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [Nat.mul_comm]
    omega)
  have hrows : (w 0,w 1) ∈ possibleRowSizes := scan_rows r s (by dsimp [r,s]; omega) hdiv
  have ht : arithmeticTest (w 0) (w 1) (w 2) (w 4) = true := by
    change decide (_ ∧ _ ∧ _) = true
    simp only [decide_eq_true_eq, hc]
    exact ⟨h₀,h₂,h₄⟩
  exact hc ▸ scan34 (w 0) (w 1) (w 2) (w 4) hrows ha hc' ht
