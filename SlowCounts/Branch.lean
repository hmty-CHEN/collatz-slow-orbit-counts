import ExtremeStopping.Intervals.Slow
import Mathlib.Combinatorics.Pigeonhole

/-!
# Many branches at a fixed clock

`Extreme.Branch` supplies two inverse segments at every target. Counting needs
the full number `K`. The avoidance of `1` and the size bounds are AxelHu's
`Stretched` estimates, reused unchanged.
-/

namespace Extreme.Sharp

/-- `K` distinct inverse segments with `B` odd steps and clock `H` at every
positive odd target not divisible by three. -/
def Wide (K B H : ℕ) : Prop :=
  ∀ u, UnitOdd u → ∃ f : Fin K → ℕ, Function.Injective f ∧ ∀ i, Segment u (f i) H B

theorem wide_of_words {K l H : ℕ}
    (h : ∀ x : ℕ, ∃ F : Finset Word, 2*(H+1)*K ≤ F.card ∧
      ∀ w ∈ F, w.length = l ∧ clk w + 14 ≤ H ∧ Legal w x) : Wide K (l+2) H := by
  classical
  intro u hu
  obtain ⟨e,x,he⟩ := unit_code hu.unit
  obtain ⟨F,hcard,hF⟩ := h x
  have pre : ∀ w : F, ∃ (b : ℕ) (t : Fin (H+1)) (f : Bool),
      Segment u b H (l+2) ∧ clk w.val + ecost e = t.val + ecost f ∧
      2 ^ (clk w.val + ecost e) * u =
        bias w.val + 3 ^ l * (2 ^ ecost f * (T^[H-t.val] b)) := by
    intro w
    obtain ⟨hl,hc,hx⟩ := hF w.val w.property
    obtain ⟨a,t,f,p,ht,hp⟩ := (hx.toNative he).segment hu.odd
    have ht' : t+13 ≤ H := by
      have := ecost_bounds e
      have := ecost_bounds f
      omega
    obtain ⟨b,q⟩ := two_pad (t := H-t) p.live (by omega)
    refine ⟨b,⟨t,by omega⟩,f,?_,ht,?_⟩
    · simpa only [hl, Nat.add_sub_of_le (by omega : t ≤ H)] using p.append q
    · simpa only [hl, q.run] using hp
  choose b t f hb using pre
  let label : F → Fin (H+1) × Bool := fun w => (t w, f w)
  obtain ⟨y,hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := K) label (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe]
    linarith only [hcard])
  obtain ⟨S,hS,hSK⟩ := Finset.exists_subset_card_eq hy
  let g : Fin K → F := fun i => ((S.equivFinOfCardEq hSK).symm i).val
  have hg : Function.Injective g :=
    Subtype.val_injective.comp (S.equivFinOfCardEq hSK).symm.injective
  have hlab (i : Fin K) : label (g i) = y :=
    (Finset.mem_filter.mp (hS ((S.equivFinOfCardEq hSK).symm i).property)).2
  refine ⟨fun i => b (g i),?_,fun i => (hb (g i)).1⟩
  intro i j hd
  change b (g i) = b (g j) at hd
  apply hg
  have heq := (hlab i).trans (hlab j).symm
  have ht : t (g i) = t (g j) := congrArg Prod.fst heq
  have hf : f (g i) = f (g j) := congrArg Prod.snd heq
  apply Subtype.ext
  have hw := (hF (g i).val (g i).property).1
  have hv := (hF (g j).val (g j).property).1
  apply native_injective (u := u) (b := T^[H-(t (g j)).val] (b (g j))) (e := e)
    (f := f (g j)) (t := (t (g j)).val) (hw.trans hv.symm)
  · simpa only [ht,hf] using (hb (g i)).2.1
  · exact (hb (g j)).2.1
  · simpa only [ht,hf,hd,hw] using (hb (g i)).2.2
  · simpa only [hv] using (hb (g j)).2.2

theorem Wide.repeatMany {K B H : ℕ} (h : Wide K B H) (hd : 3^B ≤ 2^H)
    {u : ℕ} (hu : UnitOdd u) {p : ℕ} (ht : p*3^B < u) :
    ∃ F : Finset ℕ, F.card = K ^ p ∧
      ∀ b ∈ F, Stretched u b (p*H) (p*B) (p*3^B) := by
  classical
  induction p with
  | zero =>
    exact ⟨{u},by simp, by simpa using Stretched.start hu⟩
  | succ p ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨F,hcard,hF⟩ := ih ((Nat.le_add_right _ _).trans_lt ht)
    have step : ∀ b : F, ∃ f : Fin K → ℕ,
        Function.Injective f ∧ ∀ i, Segment b.val (f i) H B :=
      fun b => h _ (hF _ b.property).live
    choose f hf using step
    let out : F × Fin K → ℕ := fun a => f a.1 a.2
    have hinj : Function.Injective out := by
      rintro ⟨b,i⟩ ⟨c,j⟩ he
      change f b i = f c j at he
      have h0 := ((hf b).2 i).run
      rw [he, ((hf c).2 j).run] at h0
      have hbc : b = c := Subtype.ext h0.symm
      subst c
      exact Prod.ext rfl ((hf b).1 he)
    refine ⟨Finset.univ.image out,?_,?_⟩
    · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_prod,
          Fintype.card_fin,Fintype.card_coe,hcard,pow_succ]
    · intro x hx
      obtain ⟨⟨b,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
      have h1 := hF b.val b.property
      have hdrift : 3 ^ (p*B) ≤ 2 ^ (p*H) := by
        rw [Nat.mul_comm p B,Nat.mul_comm p H,pow_mul,pow_mul]
        exact Nat.pow_le_pow_left hd p
      simp only [Nat.succ_mul]
      exact h1.next ((hf b).2 i) hdrift (h1.buffer hdrift ht)

theorem Wide.fill {K B H : ℕ} (h : Wide K B H) (hd : 3^B ≤ 2^H)
    {u : ℕ} (hu : UnitOdd u) {p r t : ℕ} (ht : 6*r+13 ≤ t)
    (hb : p * 3^B + 3^(r+2) < u) :
    ∃ F : Finset ℕ, F.card = K ^ p ∧
      ∀ b ∈ F, Stretched u b (p*H+t) (p*B+(r+2)) (p*3^B+3^(r+2)) := by
  classical
  obtain ⟨F,hc,hF⟩ := h.repeatMany hd hu ((Nat.le_add_right _ _).trans_lt hb)
  have hs : ∀ b : F, ∃ c, Segment b.val c t (r+2) := fun b =>
    pad_many (hF _ b.property).live ht
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro b c he
    have hi := (hf b).run
    rw [he, (hf c).run] at hi
    exact Subtype.ext hi.symm
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe,hc]
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    have h1 := hF b.val b.property
    have h2 : 3 ^ (p*B) ≤ 2 ^ (p*H) := by
      rw [Nat.mul_comm p B,Nat.mul_comm p H,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left hd p
    exact h1.next (hf b) h2 (h1.buffer h2 hb)

/-- `K ^ p` starts with the prescribed first hitting time `n` of `1`. -/
theorem Wide.integer_supply {K B H : ℕ} (h : Wide K B H) (hd : 3^B ≤ 2^H)
    (p r s n : ℕ) (hs : 4 ≤ s)
    (ht : p*H+s+6+(6*r+13) ≤ n)
    (hbuf : 1+3*(p*3^B+3^(r+2)) < 2^s) :
    ∃ F : Finset ℕ, F.card = K^p ∧ ∀ b ∈ F, UnitOdd b ∧ First b 1 n ∧
      3^(p*B+(r+3))*b ≤ 2^n ∧
      2^s*2^n ≤ 2^s*(3^(p*B+(r+3))*b) + 2^n*(1+3*(p*3^B+3^(r+2))) := by
  obtain ⟨q,u,hq,hq',hu,he,hf⟩ := start_high s hs
  have hp : 2^s ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq.le
  have hb : p*3^B+3^(r+2) < u := by omega
  let t := n-(q+p*H)
  obtain ⟨F,hF,hg⟩ := h.fill hd hu (t := t) (by unfold t; omega) hb
  refine ⟨F,hF,?_⟩
  intro b hx
  have h1 := hg _ hx
  have hn : n = q+(p*H+t) := by unfold t; omega
  have hm : p*B+(r+3) = p*B+(r+2)+1 := by omega
  refine ⟨h1.live,⟨?_,?_⟩,?_,?_⟩
  · rw [hn,Function.iterate_add_apply,h1.run,hf.1]
  · intro j hj
    by_cases hlt : j < p*H+t
    · exact h1.avoid _ hlt
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
    rw [add_comm (p*H+t),Function.iterate_add_apply,h1.run]
    exact hf.2 i (by omega)
  · rw [hm,pow_succ' 3,hn,pow_add 2 q,he]
    have hhi := h1.upper
    nlinarith only [hhi, Nat.zero_le ((2:ℕ)^(p*H+t))]
  · let L := p * 3^B + 3^(r+2)
    let U := 3^(p*B+(r+2)) * b
    let V := 2 ^ (p*H+t)
    have hl : V*u ≤ U + V*L := h1.lower
    have h0 : 2 ^ n ≤ 3*U + V*(1+3*L) := by
      rw [hn,pow_add 2 q,he]
      change (3*u+1)*V ≤ _
      nlinarith only [hl]
    have hp' : 2^s * V ≤ 2^n := by
      rw [hn,pow_add 2 q]
      exact Nat.mul_le_mul_right _ hp
    have h2 := Nat.mul_le_mul_left (2^s) h0
    have h3 := Nat.mul_le_mul_right (1+3*L) hp'
    rw [hm,pow_succ' 3,mul_assoc 3]
    change 2^s*2^n ≤ 2^s*(3*U) + 2^n*(1+3*L)
    nlinarith only [h2,h3]

end Extreme.Sharp
