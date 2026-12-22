import Mathlib

/-- The double star with `a` leaves at one centre and `b` leaves at the other, written `P2(a,b)`
in the edition. Its vertex set is `Fin (a + b + 2)`: vertices `0` and `1` are the two adjacent
centres, vertices `2` to `a + 1` are the leaves of vertex `0`, and vertices `a + 2` to `a + b + 1`
are the leaves of vertex `1`. -/
def doubleStar (a b : ℕ) : SimpleGraph (Fin (a + b + 2)) :=
  SimpleGraph.fromRel fun u v =>
    (u.val = 0 ∧ v.val = 1) ∨
      (u.val = 0 ∧ 2 ≤ v.val ∧ v.val < a + 2) ∨
      (u.val = 1 ∧ a + 2 ≤ v.val)

/-- The integer adjacency matrix of a simple graph on `Fin n`, with entry `1` for adjacent
vertices and `0` otherwise. Adjacency is decided classically, so no decidability instance is
needed. -/
noncomputable def adjacencyInt {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => @ite ℤ (G.Adj i j) (Classical.propDecidable _) 1 0

/-- Two graphs on the same vertex set are cospectral when their adjacency matrices have the same
characteristic polynomial, equivalently the same eigenvalues with multiplicities. -/
def AreCospectral {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  (adjacencyInt G).charpoly = (adjacencyInt H).charpoly

/-- The conjecture of Barranca and Barrus in the conclusion of arXiv 2506.06934v1: for every
`k > 2` the double star `P2(4,k)` has two cospectral mates that are not isomorphic to each other,
that is, two graphs on the same `k + 6` vertices that have its spectrum, are not isomorphic to it
and are not isomorphic to one another. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 < k →
    ∃ G H : SimpleGraph (Fin (4 + k + 2)),
      AreCospectral G (doubleStar 4 k) ∧ AreCospectral H (doubleStar 4 k) ∧
        IsEmpty (G ≃g doubleStar 4 k) ∧ IsEmpty (H ≃g doubleStar 4 k) ∧ IsEmpty (G ≃g H)
