import OMAStatements.S_arxiv_2606_17366
import Mathlib.Tactic

namespace OMA.S_arxiv_2606_17366

/-- Vertex 0 is closer to every other vertex than any two distinct nonzero vertices are. -/
lemma near_zero : ∀ u v : Vertex, u ≠ 0 → v ≠ 0 → u ≠ v →
    squaredDistance 0 u ≤ squaredDistance u v := by
  decide

lemma sq_comm (u v : Vertex) : squaredDistance u v = squaredDistance v u := by
  simp only [squaredDistance]
  ring

lemma near_zero' (u v : Vertex) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (squaredDistance 0 u : ℝ) ≤ (squaredDistance u v : ℝ) := by
  exact_mod_cast near_zero u v hu hv huv

lemma negZ2 (x : ZMod 2) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  have h : (2 : ZMod 2) = 0 := by decide
  calc x + x = 2 * x := by ring
    _ = 0 * x := by rw [h]
    _ = 0 := zero_mul x

end OMA.S_arxiv_2606_17366

open OMA.S_arxiv_2606_17366

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_17366.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · unfold projectedGeneralPosition
    decide
  · set unknotted : Polygon :=
      ⟨![0, 1, 4, 3, 6, 2, 5], ![0, 1, 5, 3, 2, 6, 4], by decide, by decide⟩ with hu
    set trefoil : Polygon :=
      ⟨![0, 1, 4, 2, 5, 3, 6], ![0, 1, 3, 5, 2, 4, 6], by decide, by decide⟩ with ht
    have hrange : ∀ p : Polygon, Set.range (cloud ∘ p) = Set.range cloud := by
      intro p
      ext x
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨p i, hi⟩
      · rintro ⟨j, hj⟩
        obtain ⟨i, rfl⟩ := p.surjective j
        exact ⟨i, hj⟩
    have hd : diagram trefoil =
        [⟨0, 4, 132, 31, 58, 192⟩, ⟨2, 4, 290, 109, 215, -1098⟩,
         ⟨2, 6, 95, 65, 45, 525⟩] := by
      unfold diagram
      decide
    have hv : visits trefoil =
        [⟨0, 31, 132, 0, true⟩, ⟨2, 109, 290, 1, false⟩, ⟨2, 65, 95, 2, true⟩,
         ⟨4, 58, 132, 0, false⟩, ⟨4, 215, 290, 1, true⟩, ⟨6, 45, 95, 2, false⟩] := by
      simp [visits, hd, List.mergeSort]
    refine ⟨unknotted, trefoil, ?_, ?_, ?_, ?_⟩
    · rw [hrange unknotted, hrange trefoil]
    · unfold diagram
      decide
    · unfold regularDiagram
      constructor
      · decide
      · rw [hv]
        decide
    · rw [gaussWord, hv]
      decide
  · intro s c
    let f : ConeChain s :=
      { coeff := fun u v => if u = 0 ∨ v = 0 then 0 else c.coeff u v
        symm := by
          intro u v
          by_cases huv : u = 0 ∨ v = 0
          · rw [if_pos huv, if_pos (by tauto : v = 0 ∨ u = 0)]
          · rw [if_neg huv, if_neg (by tauto : ¬ (v = 0 ∨ u = 0)), c.symm u v]
        diagonal := by
          intro u
          by_cases h : u = 0
          · rw [if_pos (Or.inl h)]
          · rw [if_neg (by tauto : ¬ (u = 0 ∨ u = 0)), c.diagonal u]
        apex := by
          intro u
          rw [if_pos (Or.inl rfl)]
        supported := by
          intro u v hne
          by_cases h : u = 0 ∨ v = 0
          · rw [if_pos h] at hne
            exact absurd rfl hne
          · have hu : u ≠ 0 := by tauto
            have hv : v ≠ 0 := by tauto
            rw [if_neg h] at hne
            have huv : u ≠ v := by
              intro he
              exact hne (by rw [he, c.diagonal v])
            have hle : (squaredDistance u v : ℝ) ≤ s := by
              by_contra hlt
              push_neg at hlt
              exact hne (c.supported u v hlt)
            have h1 : (squaredDistance 0 v : ℝ) ≤ (squaredDistance u v : ℝ) := by
              have := near_zero' v u hv hu (Ne.symm huv)
              rwa [sq_comm v u] at this
            exact ⟨hle, le_trans (near_zero' u v hu hv huv) hle, le_trans h1 hle⟩ }
    have hfc : ∀ u v, f.coeff u v = (if u = 0 ∨ v = 0 then 0 else c.coeff u v) := by
      intro u v
      rfl
    have hsum : ∀ w : Vertex, w ≠ 0 → (∑ k, f.coeff w k) = c.coeff w 0 := by
      intro w hw
      have hstep : ∀ k, f.coeff w k = (if k = 0 then 0 else c.coeff w k) := by
        intro k
        rw [hfc]
        by_cases hk : k = 0
        · subst hk
          simp
        · have hw0 : ¬ (w = 0 ∨ k = 0) := by
            rintro (h | h)
            · exact hw h
            · exact hk h
          rw [if_neg hw0, if_neg hk]
      have hdiff : (∑ k, (if k = 0 then c.coeff w k else 0)) = c.coeff w 0 := by
        rw [Finset.sum_ite_eq' Finset.univ 0 (fun k => c.coeff w k)]
        simp
      have hsplit : (∑ k, c.coeff w k)
          = (∑ k, (if k = 0 then c.coeff w k else 0))
            + (∑ k, (if k = 0 then (0 : ZMod 2) else c.coeff w k)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = 0 <;> simp [hk]
      have h0 : (∑ k, (if k = 0 then (0 : ZMod 2) else c.coeff w k)) + c.coeff w 0 = 0 := by
        have := hsplit
        rw [hdiff, c.closed w] at this
        rw [add_comm]
        exact this.symm
      have hfin : (∑ k, (if k = 0 then (0 : ZMod 2) else c.coeff w k)) = c.coeff w 0 := by
        have h := eq_neg_of_add_eq_zero_left h0
        rw [negZ2] at h
        exact h
      calc (∑ k, f.coeff w k)
          = ∑ k, (if k = 0 then (0 : ZMod 2) else c.coeff w k) :=
            Finset.sum_congr rfl (fun k _ => hstep k)
        _ = c.coeff w 0 := hfin
    refine ⟨f, ?_⟩
    intro u v
    by_cases huv : u = v
    · subst huv
      simp [ConeChain.boundary, c.diagonal u]
    · by_cases hu : u = 0
      · subst hu
        have hv : v ≠ 0 := by simpa [eq_comm] using huv
        simp only [ConeChain.boundary, if_neg huv]
        rw [hsum v hv]
        exact c.symm v 0
      · by_cases hv : v = 0
        · subst hv
          simp [ConeChain.boundary, huv, hu, hsum u hu]
        · simp [ConeChain.boundary, huv, hu, hv, hfc]
