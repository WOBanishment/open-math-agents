import OMAStatements.S_mo_264127

/-!
# Reduction to counts of finite contact words

For a sample of maximum degree `d`, take copies indexed by the Boolean cube.
Vertex `a` uses its first `d - degree a` coordinates to join copies. This
completes the graph to a finite regular graph and preserves the full source
neighborhood. The padding identity transfers probabilities between the two
alphabets. Coefficientwise domination on finite regular graphs then suffices.
-/

namespace OMA.R_mo_264127_R2

open OMA.S_mo_264127

/-- Separate the positions of contacts whose two endpoints lie in the old alphabet. -/
def H1 : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (e : A ↪ B) (R : A → A → Prop)
    (i j : A) (n : ℕ),
    successes (fun u v => ∃ a b, e a = u ∧ e b = v ∧ R a b) (e i) (e j) n =
      ∑ k ∈ Finset.range (n + 1), n.choose k * successes R i j k *
        (Fintype.card B ^ 2 - Fintype.card A ^ 2) ^ (n - k)

/-- At each fixed word length, compare two counts on the same ordered-pair alphabet. -/
def H2 : Prop :=
  ∀ (A : Type) [Fintype A] (K : SimpleGraph A) [K.LocallyFinite] (d : ℕ),
    K.IsRegularOfDegree d → ∀ (i j : A), K.Adj i j → ∀ k : ℕ,
      successes K.Adj i j k ≤ successes (clique K.Adj i) i j k

/-- Saturate missing degrees in extra layers without adding neighbors at the source. -/
lemma finite_completion {A : Type} [Fintype A] (G : SimpleGraph A) [G.LocallyFinite]
    (d : ℕ) (hd : ∀ v, G.degree v ≤ d) (i : A) (hi : G.degree i = d) :
    ∃ (B : Type) (_ : Fintype B) (K : SimpleGraph B) (_ : K.LocallyFinite) (e : A ↪ B),
      K.IsRegularOfDegree d ∧ (∀ a b, G.Adj a b → K.Adj (e a) (e b)) ∧
      (∀ v, K.Adj (e i) v ↔ ∃ b, e b = v ∧ G.Adj i b) := by
  classical
  let L := Fin d → Bool
  let flip (s : L) (k : ℕ) : L := fun r => if r.val = k then !(s r) else s r
  have invol (s : L) (k : ℕ) : flip (flip s k) k = s := by
    funext r
    by_cases h : r.val = k <;> simp [flip, h]
  have flip_ne (s : L) (k : Fin d) : flip s k.val ≠ s := by
    intro he
    have h := congrFun he k
    cases hs : s k <;> simp [flip, hs] at h
  have inj (s : L) {k l : ℕ} (hk : k < d) (he : flip s k = flip s l) : k = l := by
    by_contra h
    let r : Fin d := ⟨k, hk⟩
    have he' := congrFun he r
    cases hs : s r <;> simp [flip, r, h] at hs he'
  let K : SimpleGraph (A × L) := {
    Adj := fun x y => (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ ∃ k : Fin (d - G.degree x.1), y.2 = flip x.2 k.val)
    symm := ⟨by
      rintro ⟨a,s⟩ ⟨b,t⟩ (⟨hst,hab⟩ | ⟨hab,k,hk⟩)
      · exact Or.inl ⟨hst.symm, hab.symm⟩
      · change a = b at hab
        subst b
        change t = flip s k.val at hk
        exact Or.inr ⟨rfl,k,by rw [show (a,s).2 = s from rfl, show (a,t).2 = t from rfl, hk, invol]⟩⟩
    loopless := ⟨by
      rintro ⟨a,s⟩ (⟨_,ha⟩ | ⟨_,k,hk⟩)
      · exact G.loopless.irrefl _ ha
      · exact flip_ne s ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ hk.symm⟩ }
  let : K.LocallyFinite := fun _ => Fintype.ofFinite _
  let e : A ↪ A × L := ⟨fun a => (a, fun _ => false), fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨A × L, inferInstance, K, inferInstance, e, ?_, ?_, ?_⟩
  · rintro ⟨a,s⟩
    let f : G.neighborSet a ⊕ Fin (d - G.degree a) → K.neighborSet (a,s)
          | .inl b => ⟨(b.val,s), Or.inl ⟨rfl,b.property⟩⟩
          | .inr k => ⟨(a,flip s k.val), Or.inr ⟨rfl,k,rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro (b|k) (c|l) he
        · apply congrArg Sum.inl
          exact Subtype.ext (congrArg (fun z => z.val.1) he)
        · have h : b.val = a := congrArg (fun z => z.val.1) he
          exact (G.ne_of_adj b.property h.symm).elim
        · have h : a = c.val := congrArg (fun z => z.val.1) he
          exact (G.ne_of_adj c.property h).elim
        · apply congrArg Sum.inr
          exact Fin.ext (inj s (lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            (congrArg (fun z => z.val.2) he))
      · rintro ⟨⟨b,t⟩,hb⟩
        rcases hb with ⟨hs,ha⟩ | ⟨ha,k,hk⟩
        · exact ⟨Sum.inl ⟨b,ha⟩, Subtype.ext (Prod.ext rfl hs)⟩
        · exact ⟨Sum.inr k, Subtype.ext (Prod.ext ha hk.symm)⟩
    have hc := Fintype.card_congr (Equiv.ofBijective f hf)
    rw [Fintype.card_sum, Fintype.card_fin, G.card_neighborSet_eq_degree,
      K.card_neighborSet_eq_degree] at hc
    have hb := hd a
    omega
  · exact fun a b h => Or.inl ⟨rfl,h⟩
  · rintro ⟨b,t⟩
    constructor
    · rintro (⟨hs,ha⟩ | ⟨_,k,_⟩)
      · exact ⟨b,Prod.ext rfl hs,ha⟩
      · have hk : k.val < d - G.degree i := k.isLt
        omega
    · rintro ⟨b',he,ha⟩
      exact he ▸ Or.inl ⟨rfl,ha⟩

private lemma sum_successes {A : Type} [Fintype A] (R : A → A → Prop) (i j : A) (t : ℝ) :
    Summable (fun k : ℕ => (successes R i j k : ℝ) * t^k / (k.factorial : ℝ)) := by
  classical
  refine Summable.of_norm_bounded (g := fun k : ℕ =>
    (((Fintype.card A : ℝ)^2 * |t|)^k) / (k.factorial : ℝ))
    (Real.summable_pow_div_factorial _) ?_
  intro k
  have hb : successes R i j k ≤ ((Fintype.card A)^2)^k := by
    unfold successes
    refine (Finset.card_filter_le _ _).trans_eq ?_
    simp [sq]
  have hr : (successes R i j k : ℝ) ≤ ((Fintype.card A : ℝ)^2)^k := by exact_mod_cast hb
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow]
  gcongr

/-- The Cauchy product for dummy contacts cancels the change in the Poisson rate. -/
private lemma prob_padding (words : H1) {A B : Type} [Fintype A] [Fintype B]
    (e : A ↪ B) (R : A → A → Prop) (i j : A) (t : ℝ) :
    prob R i j t = prob (fun u v => ∃ a b, e a = u ∧ e b = v ∧ R a b) (e i) (e j) t := by
  let T : B → B → Prop := fun u v => ∃ a b, e a = u ∧ e b = v ∧ R a b
  let D := Fintype.card B ^ 2 - Fintype.card A ^ 2
  have hcard : Fintype.card A ≤ Fintype.card B := Fintype.card_le_of_injective e e.injective
  have hsquare : Fintype.card A ^ 2 ≤ Fintype.card B ^ 2 := by gcongr
  have hD : (D : ℝ) = (Fintype.card B : ℝ)^2 - (Fintype.card A : ℝ)^2 := by
    simp [D, Nat.cast_sub hsquare]
  let f (k : ℕ) : ℝ := (successes R i j k : ℝ) * t^k / (k.factorial : ℝ)
  let g (k : ℕ) : ℝ := ((D : ℝ) * t)^k / (k.factorial : ℝ)
  have hconv (n : ℕ) :
      (successes T (e i) (e j) n : ℝ) * t^n / (n.factorial : ℝ) =
        ∑ k ∈ Finset.range (n+1), f k * g (n-k) := by
    rw [show successes T (e i) (e j) n = _ from words A B e R i j n]
    push_cast
    rw [Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range_succ_iff.mp hk
    have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hpow : t^n = t^k * t^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    dsimp only [f,g,D]
    rw [hpow, mul_pow]
    field_simp
    rw [← hfac]
    ring
  have hf : Summable (fun k => ‖f k‖) := by
    simpa only [f, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast] using
      sum_successes R i j |t|
  have hg : Summable (fun k => ‖g k‖) := by
    simpa only [g, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
      Real.summable_pow_div_factorial |(D : ℝ) * t|
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (f := f) (g := g) hf hg
  have hgen : (∑' n, (successes T (e i) (e j) n : ℝ) * t^n / (n.factorial : ℝ)) =
      (∑' k, f k) * Real.exp ((D : ℝ) * t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (tsum_congr hconv).trans hprod.symm
  change Real.exp (-(Fintype.card A : ℝ)^2*t) * (∑' k, f k) =
    Real.exp (-(Fintype.card B : ℝ)^2*t) *
      (∑' n, (successes T (e i) (e j) n : ℝ) * t^n / (n.factorial : ℝ))
  rw [hgen, mul_comm (∑' k, f k) (Real.exp _), ← mul_assoc, ← Real.exp_add]
  congr 2
  rw [hD]
  ring

private lemma prob_le_of_counts {A : Type} [Fintype A] {R T : A → A → Prop}
    {i j : A} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ k, successes R i j k ≤ successes T i j k) : prob R i j t ≤ prob T i j t := by
  unfold prob
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Summable.tsum_le_tsum _ (sum_successes R i j t) (sum_successes T i j t)
  intro k
  have hcast : (successes R i j k : ℝ) ≤ (successes T i j k : ℝ) := by exact_mod_cast h k
  gcongr

private lemma counts_mono {A : Type} [Fintype A] {R T : A → A → Prop}
    (h : ∀ a b, R a b → T a b) (i j : A) (k : ℕ) :
    successes R i j k ≤ successes T i j k := by
  classical
  have hm (n : ℕ) (w : Fin n → A × A) (a : A) : hit R a j n w → hit T a j n w := by
    induction n generalizing a with
    | zero => exact id
    | succ n ih =>
      rintro (hx | ⟨he,hr,hx⟩)
      · exact Or.inl (ih _ _ hx)
      · exact Or.inr ⟨he,h _ _ hr,ih _ _ hx⟩
  unfold successes
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm _ w i (Finset.mem_filter.mp hw).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_264127.main := by
  classical
  intro padding count V G inst d hreg S i j hij hfull t ht
  let F : SimpleGraph S := G.induce (S : Set V)
  let : F.LocallyFinite := fun _ => Fintype.ofFinite _
  have deg_le (a : S) : F.degree a ≤ d := by
    have hn : Fintype.card (F.neighborSet a) ≤ Fintype.card (G.neighborSet a.val) :=
      Fintype.card_le_of_injective
        (fun z : F.neighborSet a => (⟨z.val.val,z.property⟩ : G.neighborSet a.val))
        (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet a.val => z.val) he)))
    simpa only [SimpleGraph.card_neighborSet_eq_degree, hreg a.val] using hn
  have deg_i : F.degree i = d := by
    let f : F.neighborSet i → G.neighborSet i.val :=
      fun z => ⟨z.val.val,z.property⟩
    have hf : Function.Bijective f := by
      constructor
      · exact fun _ _ he => Subtype.ext (Subtype.ext
          (congrArg (fun z : G.neighborSet i.val => z.val) he))
      · rintro ⟨v,hv⟩
        exact ⟨⟨⟨v,hfull v hv⟩,hv⟩,rfl⟩
    simpa only [SimpleGraph.card_neighborSet_eq_degree, hreg i.val] using
      Fintype.card_congr (Equiv.ofBijective f hf)
  obtain ⟨B, fB, K, loc, e, kr, edge, root⟩ := finite_completion F d deg_le i deg_i
  let : Fintype B := fB
  let : K.LocallyFinite := loc
  have kedge := edge i j hij
  have clique_eq :
      (fun u v => ∃ a b, e a = u ∧ e b = v ∧ clique F.Adj i a b) = clique K.Adj (e i) := by
    funext u v
    apply propext
    constructor
    · rintro ⟨a,b,rfl,rfl,hab,ha,hb⟩
      exact ⟨fun he => hab (e.injective he),
        ha.elim (fun he => Or.inl (congrArg e he)) (fun hh => Or.inr (edge _ _ hh)),
        hb.elim (fun he => Or.inl (congrArg e he)) (fun hh => Or.inr (edge _ _ hh))⟩
    · rintro ⟨hne,hu,hv⟩
      have pre (z : B) (hz : z = e i ∨ K.Adj (e i) z) :
          ∃ a, e a = z ∧ (a = i ∨ F.Adj i a) := by
        rcases hz with he | hh
        · exact ⟨i,he.symm,Or.inl rfl⟩
        · obtain ⟨a,ha,hb⟩ := (root z).mp hh
          exact ⟨a,ha,Or.inr hb⟩
      obtain ⟨a,rfl,ha⟩ := pre u hu
      obtain ⟨b,rfl,hb⟩ := pre v hv
      exact ⟨a,b,rfl,rfl,fun he => hne (congrArg e he),ha,hb⟩
  change prob F.Adj i j t ≤ prob (clique F.Adj i) i j t
  rw [prob_padding padding e F.Adj i j t, prob_padding padding e (clique F.Adj i) i j t, clique_eq]
  apply le_trans (prob_le_of_counts ht (T := K.Adj) (counts_mono ?_ _ _))
  · exact prob_le_of_counts ht (count B K d kr (e i) (e j) kedge)
  · rintro _ _ ⟨a,b,rfl,rfl,hab⟩
    exact edge a b hab

end OMA.R_mo_264127_R2

