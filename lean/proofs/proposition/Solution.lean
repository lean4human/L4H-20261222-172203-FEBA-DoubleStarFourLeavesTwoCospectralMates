import Target
import Classification

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨G,H,hG,hH,hnG,hnH,hn⟩ := h 34 (by decide)
  rcases cospectral_classification hG with g|g
  · exact g.elim hnG.false
  rcases cospectral_classification hH with j|j
  · exact j.elim hnH.false
  · exact g.elim (fun g => j.elim (fun j => hn.false (RelIso.trans g j.symm)))
