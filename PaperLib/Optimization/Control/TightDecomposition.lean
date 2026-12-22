module

public import PaperLib.Optimization.Control.MixedMonotone

import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Tight Minimax Decomposition Functions for Continuous Discrete-Time Maps

Construction, global continuity, monotonicity/antitonicity, optimality (tightness among all
decomposition functions), and termwise sum relaxation inequalities for the tight minimax
decomposition function of an arbitrary continuous map
`f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)`, following Yang et al. (2019)
and Coogan (2020):

## Main declarations

1. **Tight minimax decomposition**: `Dynamics.tightDecompFun`, `Dynamics.tightDecompFun_def`,
   `Dynamics.tightDecompFun_apply`, `Dynamics.tightDecompFun_eq_sInf_of_le`,
   `Dynamics.tightDecompFun_eq_sSup_of_le`, `Dynamics.continuous_tightDecompFun`,
   `Dynamics.tightDecompFun_mono_left`, `Dynamics.tightDecompFun_anti_right`, and
   `Dynamics.isDecompositionFun_tightDecompFun`.
2. **Tightness and termwise sum relaxations**: `Dynamics.le_tightDecompFun_of_le`,
   `Dynamics.tightDecompFun_le_of_le`, `Dynamics.Icc_tightDecompFun_subset_of_isDecompositionFun`,
   `Dynamics.tightDecompFun_add_le`, and `Dynamics.le_tightDecompFun_add`.

## References

* Moritz Heinlein, Sankaranarayanan Subramanian, Sergio Lucia, *Robust Model Predictive Control
  Exploiting Monotonicity Properties*, arXiv:2408.17348 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace Dynamics

section TightDecomposition

variable {n_x n_u n_p n_y : ℕ}
  {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}

/-- Tight minimax decomposition function `tightDecompFun f x₁ p₁ u x₂ p₂ i` via coordinatewise
splicing over the minimal enclosing box `Set.Icc (min a b) (max a b)`. -/
noncomputable def tightDecompFun
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (x₁ : Fin n_x → ℝ) (p₁ : Fin n_p → ℝ) (u : Fin n_u → ℝ)
    (x₂ : Fin n_x → ℝ) (p₂ : Fin n_p → ℝ) (i : Fin n_y) : ℝ :=
  let a := Sum.elim x₁ p₁; let b := Sum.elim x₂ p₂
  let box := Set.Icc (fun k ↦ min (a k) (b k)) (fun k ↦ max (a k) (b k))
  sInf ((fun z₁ ↦ sSup ((fun z₂ ↦
    f ((fun k ↦ if a k ≤ b k then z₁ k else z₂ k) ∘ Sum.inl) u
      ((fun k ↦ if a k ≤ b k then z₁ k else z₂ k) ∘ Sum.inr) i) '' box)) '' box)

/-- Definitional unfolding of `Dynamics.tightDecompFun`. -/
theorem tightDecompFun_def (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)) :
    tightDecompFun f = fun x₁ p₁ u x₂ p₂ i ↦
      let a := Sum.elim x₁ p₁; let b := Sum.elim x₂ p₂
      let box := Set.Icc (fun k ↦ min (a k) (b k)) (fun k ↦ max (a k) (b k))
      sInf ((fun z₁ ↦ sSup ((fun z₂ ↦
        f ((fun k ↦ if a k ≤ b k then z₁ k else z₂ k) ∘ Sum.inl) u
          ((fun k ↦ if a k ≤ b k then z₁ k else z₂ k) ∘ Sum.inr) i) '' box)) '' box) := by rfl

/-- Pointwise evaluation of `Dynamics.tightDecompFun`. -/
lemma tightDecompFun_apply
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    (x₁ : Fin n_x → ℝ) (p₁ : Fin n_p → ℝ) (u : Fin n_u → ℝ)
    (x₂ : Fin n_x → ℝ) (p₂ : Fin n_p → ℝ) (i : Fin n_y) :
    tightDecompFun f x₁ p₁ u x₂ p₂ i =
      let a := Sum.elim x₁ p₁; let b := Sum.elim x₂ p₂
      let box := Set.Icc (fun k ↦ min (a k) (b k)) (fun k ↦ max (a k) (b k))
      sInf ((fun z₁ ↦ sSup ((fun z₂ ↦
        f ((fun k ↦ if a k ≤ b k then z₁ k else z₂ k) ∘ Sum.inl) u
          ((fun k ↦ if a k ≤ b k then z₁ k else z₂ k) ∘ Sum.inr) i) '' box)) '' box) := by rfl

private def tightBox {m n_p : ℕ} (a b : Fin m ⊕ Fin n_p → ℝ) : Set (Fin m ⊕ Fin n_p → ℝ) :=
  Set.Icc (fun k ↦ min (a k) (b k)) (fun k ↦ max (a k) (b k))

private noncomputable def tightSplice {m n_p : ℕ} (a b z₁ z₂ : Fin m ⊕ Fin n_p → ℝ) :
    Fin m ⊕ Fin n_p → ℝ := fun k ↦ if a k ≤ b k then z₁ k else z₂ k

private lemma tightBox_nonempty {m n_p : ℕ} (a b : Fin m ⊕ Fin n_p → ℝ) :
    (tightBox a b).Nonempty := ⟨fun k ↦ min (a k) (b k), fun _ ↦ le_rfl, fun _ ↦ min_le_max⟩

private lemma tightSplice_mem_tightBox {m n_p : ℕ} {a b z₁ z₂ : Fin m ⊕ Fin n_p → ℝ}
    (hz₁ : z₁ ∈ tightBox a b) (hz₂ : z₂ ∈ tightBox a b) :
    tightSplice a b z₁ z₂ ∈ tightBox a b :=
  ⟨fun k ↦ by dsimp [tightSplice]; split_ifs <;> [exact hz₁.1 k; exact hz₂.1 k],
   fun k ↦ by dsimp [tightSplice]; split_ifs <;> [exact hz₁.2 k; exact hz₂.2 k]⟩

private lemma image_tightBox_eq_image_prod {n_x n_p : ℕ}
    (g : (Fin n_x → ℝ) → (Fin n_p → ℝ) → ℝ) (x₁ x₂ : Fin n_x → ℝ) (p₁ p₂ : Fin n_p → ℝ) :
    (fun z : Fin n_x ⊕ Fin n_p → ℝ ↦ g (z ∘ Sum.inl) (z ∘ Sum.inr)) ''
        Set.Icc (Sum.elim x₁ p₁) (Sum.elim x₂ p₂) =
      (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ g q.1 q.2) ''
        (Set.Icc x₁ x₂ ×ˢ Set.Icc p₁ p₂) := by
  ext y; simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.exists]; constructor
  · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
    exact ⟨z ∘ Sum.inl, z ∘ Sum.inr, ⟨⟨fun j ↦ hz₁ (Sum.inl j), fun j ↦ hz₂ (Sum.inl j)⟩,
      ⟨fun l ↦ hz₁ (Sum.inr l), fun l ↦ hz₂ (Sum.inr l)⟩⟩, rfl⟩
  · rintro ⟨x, p, ⟨⟨hx₁, hx₂⟩, ⟨hp₁, hp₂⟩⟩, rfl⟩
    exact ⟨Sum.elim x p, ⟨by rintro (j | l) <;> [exact hx₁ j; exact hp₁ l],
      by rintro (j | l) <;> [exact hx₂ j; exact hp₂ l]⟩, rfl⟩

/-- Comparable-endpoint infimum reduction of `Dynamics.tightDecompFun` when `x₁ ≤ x₂`,
`p₁ ≤ p₂`. -/
theorem tightDecompFun_eq_sInf_of_le
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    {x₁ x₂ : Fin n_x → ℝ} {p₁ p₂ : Fin n_p → ℝ}
    (hx : x₁ ≤ x₂) (hp : p₁ ≤ p₂) (u : Fin n_u → ℝ) (i : Fin n_y) :
    tightDecompFun f x₁ p₁ u x₂ p₂ i =
      sInf ((fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ f q.1 u q.2 i) ''
        (Set.Icc x₁ x₂ ×ˢ Set.Icc p₁ p₂)) := by
  let a := Sum.elim x₁ p₁; let b := Sum.elim x₂ p₂
  have hab : a ≤ b := by rintro (j | l) <;> simp [a, b, hx _, hp _]
  have hsp : ∀ z₁ z₂, tightSplice a b z₁ z₂ = z₁ := fun z₁ z₂ ↦ by
    ext k; exact ite_eq_left_iff.mpr fun h ↦ absurd (hab k) h
  have hbox : tightBox a b = Set.Icc a b := by
    ext z; simp [tightBox, Set.mem_Icc, min_eq_left (hab _), max_eq_right (hab _)]
  rw [tightDecompFun_apply]
  change sInf ((fun z₁ ↦ sSup ((fun z₂ ↦
    f (tightSplice a b z₁ z₂ ∘ Sum.inl) u (tightSplice a b z₁ z₂ ∘ Sum.inr) i) ''
    tightBox a b)) '' tightBox a b) = _
  simp only [hsp, (tightBox_nonempty a b).image_const, csSup_singleton, hbox]
  rw [image_tightBox_eq_image_prod (fun x p ↦ f x u p i)]

/-- Comparable-endpoint supremum reduction of `Dynamics.tightDecompFun` when `x₂ ≤ x₁`,
`p₂ ≤ p₁`. -/
theorem tightDecompFun_eq_sSup_of_le
    (f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ))
    {x₁ x₂ : Fin n_x → ℝ} {p₁ p₂ : Fin n_p → ℝ}
    (hx : x₂ ≤ x₁) (hp : p₂ ≤ p₁) (u : Fin n_u → ℝ) (i : Fin n_y) :
    tightDecompFun f x₁ p₁ u x₂ p₂ i =
      sSup ((fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ f q.1 u q.2 i) ''
        (Set.Icc x₂ x₁ ×ˢ Set.Icc p₂ p₁)) := by
  let a := Sum.elim x₁ p₁; let b := Sum.elim x₂ p₂
  have hba : b ≤ a := by rintro (j | l) <;> simp [a, b, hx _, hp _]
  have hbox : tightBox a b = Set.Icc b a := by
    ext z; simp [tightBox, Set.mem_Icc, min_eq_right (hba _), max_eq_left (hba _)]
  have hsp : ∀ z₁ ∈ tightBox a b, ∀ z₂ ∈ tightBox a b, tightSplice a b z₁ z₂ = z₂ := by
    intro z₁ hz₁ z₂ hz₂; rw [hbox] at hz₁ hz₂; ext k; dsimp [tightSplice]; split_ifs with hle
    · have heq := le_antisymm hle (hba k)
      exact (le_antisymm (heq ▸ hz₁.2 k) (hz₁.1 k)).trans
        (le_antisymm (heq ▸ hz₂.2 k) (hz₂.1 k)).symm
    · rfl
  let S : ℝ := sSup ((fun z₂ ↦ f (z₂ ∘ Sum.inl) u (z₂ ∘ Sum.inr) i) '' Set.Icc b a)
  have hinner : ∀ z₁ ∈ tightBox a b, sSup ((fun z₂ ↦
      f (tightSplice a b z₁ z₂ ∘ Sum.inl) u (tightSplice a b z₁ z₂ ∘ Sum.inr) i) ''
      tightBox a b) = S := fun z₁ hz₁ ↦ by
    congr 1; ext y; simp only [Set.mem_image]; constructor
    · rintro ⟨z₂, hz₂, rfl⟩; exact ⟨z₂, hbox ▸ hz₂, by rw [hsp z₁ hz₁ z₂ hz₂]⟩
    · rintro ⟨z₂, hz₂, rfl⟩; exact ⟨z₂, hbox.symm ▸ hz₂, by rw [hsp z₁ hz₁ z₂ (hbox.symm ▸ hz₂)]⟩
  have houter : (fun z₁ ↦ sSup ((fun z₂ ↦
      f (tightSplice a b z₁ z₂ ∘ Sum.inl) u (tightSplice a b z₁ z₂ ∘ Sum.inr) i) ''
      tightBox a b)) '' tightBox a b = {S} := by
    ext y; simp only [Set.mem_image, Set.mem_singleton_iff]; constructor
    · rintro ⟨z₁, hz₁, rfl⟩; exact hinner z₁ hz₁
    · rintro rfl; obtain ⟨z₁, hz₁⟩ := tightBox_nonempty a b; exact ⟨z₁, hz₁, hinner z₁ hz₁⟩
  rw [tightDecompFun_apply]
  change sInf ((fun z₁ ↦ sSup ((fun z₂ ↦
    f (tightSplice a b z₁ z₂ ∘ Sum.inl) u (tightSplice a b z₁ z₂ ∘ Sum.inr) i) ''
    tightBox a b)) '' tightBox a b) = _
  rw [houter, csInf_singleton]
  exact (image_tightBox_eq_image_prod (fun x p ↦ f x u p i) x₂ x₁ p₂ p₁).symm ▸ rfl

private lemma continuous_eval_sum
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2))
    (i : Fin n_y) :
    Continuous (fun q : (Fin n_x ⊕ Fin n_p → ℝ) × (Fin n_u → ℝ) ↦
      f (q.1 ∘ Sum.inl) q.2 (q.1 ∘ Sum.inr) i) := by
  have h1 : Continuous (fun z : Fin n_x ⊕ Fin n_p → ℝ ↦ z ∘ Sum.inl) :=
    continuous_pi fun j ↦ continuous_apply (Sum.inl j)
  have h2 : Continuous (fun z : Fin n_x ⊕ Fin n_p → ℝ ↦ z ∘ Sum.inr) :=
    continuous_pi fun l ↦ continuous_apply (Sum.inr l)
  exact (continuous_apply i).comp
    (hf.comp ((h1.comp continuous_fst).prodMk (continuous_snd.prodMk (h2.comp continuous_fst))))

private lemma bddAbove_inner_tightDecomp
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2))
    (a b : Fin n_x ⊕ Fin n_p → ℝ) (u : Fin n_u → ℝ) (i : Fin n_y)
    {z₁ : Fin n_x ⊕ Fin n_p → ℝ} (hz₁ : z₁ ∈ tightBox a b) :
    BddAbove ((fun z₂ ↦
      f (tightSplice a b z₁ z₂ ∘ Sum.inl) u (tightSplice a b z₁ z₂ ∘ Sum.inr) i) ''
      tightBox a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    ((continuous_eval_sum hf i).comp (continuous_id.prodMk continuous_const)).continuousOn
  exact ⟨M, by rintro y ⟨z₂, hz₂, rfl⟩; exact hM ⟨_, tightSplice_mem_tightBox hz₁ hz₂, rfl⟩⟩

private lemma bddBelow_outer_tightDecomp
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2))
    (a b : Fin n_x ⊕ Fin n_p → ℝ) (u : Fin n_u → ℝ) (i : Fin n_y) :
    BddBelow ((fun z₁ ↦ sSup ((fun z₂ ↦
      f (tightSplice a b z₁ z₂ ∘ Sum.inl) u (tightSplice a b z₁ z₂ ∘ Sum.inr) i) ''
      tightBox a b)) '' tightBox a b) := by
  obtain ⟨m, hm⟩ := isCompact_Icc.bddBelow_image
    ((continuous_eval_sum hf i).comp (continuous_id.prodMk continuous_const)).continuousOn
  refine ⟨m, ?_⟩; rintro y ⟨z₁, hz₁, rfl⟩; obtain ⟨z₂, hz₂⟩ := tightBox_nonempty a b
  exact (hm ⟨_, tightSplice_mem_tightBox hz₁ hz₂, rfl⟩).trans
    (le_csSup (bddAbove_inner_tightDecomp hf a b u i hz₁) ⟨z₂, hz₂, rfl⟩)

private lemma tightDecomp_le_add_of_splice_bound
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2))
    (a b a' b' : Fin n_x ⊕ Fin n_p → ℝ) (u u' : Fin n_u → ℝ) (i : Fin n_y) (ε : ℝ)
    (happrox : ∀ z'₁ ∈ tightBox a' b', ∃ z₁ ∈ tightBox a b,
      ∀ z₂ ∈ tightBox a b, ∃ z'₂ ∈ tightBox a' b',
        f (tightSplice a b z₁ z₂ ∘ Sum.inl) u (tightSplice a b z₁ z₂ ∘ Sum.inr) i ≤
          f (tightSplice a' b' z'₁ z'₂ ∘ Sum.inl) u' (tightSplice a' b' z'₁ z'₂ ∘ Sum.inr) i + ε) :
    tightDecompFun f (a ∘ Sum.inl) (a ∘ Sum.inr) u (b ∘ Sum.inl) (b ∘ Sum.inr) i ≤
      tightDecompFun f (a' ∘ Sum.inl) (a' ∘ Sum.inr) u'
        (b' ∘ Sum.inl) (b' ∘ Sum.inr) i + ε := by
  have ha : Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr) = a := by ext (j | l) <;> rfl
  have hb : Sum.elim (b ∘ Sum.inl) (b ∘ Sum.inr) = b := by ext (j | l) <;> rfl
  have ha' : Sum.elim (a' ∘ Sum.inl) (a' ∘ Sum.inr) = a' := by ext (j | l) <;> rfl
  have hb' : Sum.elim (b' ∘ Sum.inl) (b' ∘ Sum.inr) = b' := by ext (j | l) <;> rfl
  simp only [tightDecompFun_apply, ha, hb, ha', hb']
  change sInf ((fun z₁ ↦ sSup ((fun z₂ ↦
      f (tightSplice a b z₁ z₂ ∘ Sum.inl) u (tightSplice a b z₁ z₂ ∘ Sum.inr) i) ''
      tightBox a b)) '' tightBox a b) ≤
    sInf ((fun z'₁ ↦ sSup ((fun z'₂ ↦
      f (tightSplice a' b' z'₁ z'₂ ∘ Sum.inl) u' (tightSplice a' b' z'₁ z'₂ ∘ Sum.inr) i) ''
      tightBox a' b')) '' tightBox a' b') + ε
  rw [← sub_le_iff_le_add]; refine le_csInf ((tightBox_nonempty a' b').image _) ?_
  rintro y ⟨z'₁, hz'₁, rfl⟩; rw [sub_le_iff_le_add]; obtain ⟨z₁, hz₁, hz₂_prop⟩ := happrox z'₁ hz'₁
  refine (csInf_le (bddBelow_outer_tightDecomp hf a b u i) ⟨z₁, hz₁, rfl⟩).trans ?_
  refine csSup_le ((tightBox_nonempty a b).image _) ?_
  rintro w ⟨z₂, hz₂, rfl⟩; obtain ⟨z'₂, hz'₂, hle⟩ := hz₂_prop z₂ hz₂
  linarith [le_csSup (bddAbove_inner_tightDecomp hf a' b' u' i hz'₁) ⟨z'₂, hz'₂, rfl⟩]

private lemma scalar_clamp_dist {l u l' u' x δ : ℝ}
    (hlu : l ≤ u) (hl : |l - l'| ≤ δ) (hu : |u - u'| ≤ δ) (hx : x ∈ Set.Icc l' u') :
    |max l (min x u) - x| ≤ δ := by
  rcases le_total x l with hxl | hxl
  · rw [min_eq_left (hxl.trans hlu), max_eq_left hxl, abs_of_nonneg (sub_nonneg.mpr hxl)]
    linarith [hx.1, (abs_le.mp hl).2]
  · rcases le_total x u with hxu | hxu
    · rw [min_eq_left hxu, max_eq_right hxl, sub_self, abs_zero]; exact (abs_nonneg _).trans hl
    · rw [min_eq_right hxu, max_eq_right hlu, abs_of_nonpos (sub_nonpos.mpr hxu)]
      linarith [hx.2, (abs_le.mp hu).1]

private lemma scalar_splice_dist {a b a' b' z'₁ z₂ δ : ℝ}
    (ha : |a - a'| < δ) (hb : |b - b'| < δ)
    (hz'₁ : z'₁ ∈ Set.Icc (min a' b') (max a' b'))
    (hz₂ : z₂ ∈ Set.Icc (min a b) (max a b)) :
    |(if a ≤ b then max (min a b) (min z'₁ (max a b)) else z₂) -
      (if a' ≤ b' then z'₁ else max (min a' b') (min z₂ (max a' b')))| ≤ 3 * δ := by
  rcases abs_lt.mp ha with ⟨ha1, ha2⟩; rcases abs_lt.mp hb with ⟨hb1, hb2⟩
  have hmin1 : min a' b' - δ ≤ min a b :=
    le_min (by linarith [min_le_left a' b']) (by linarith [min_le_right a' b'])
  have hmin2 : min a b - δ ≤ min a' b' :=
    le_min (by linarith [min_le_left a b]) (by linarith [min_le_right a b])
  have hmin : |min a b - min a' b'| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmax1 : max a b ≤ max a' b' + δ :=
    max_le (by linarith [le_max_left a' b']) (by linarith [le_max_right a' b'])
  have hmax2 : max a' b' ≤ max a b + δ :=
    max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
  have hmax : |max a b - max a' b'| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd1 := scalar_clamp_dist min_le_max hmin hmax hz'₁
  have hd2 := scalar_clamp_dist min_le_max
    (abs_sub_comm (min a b) _ ▸ hmin) (abs_sub_comm (max a b) _ ▸ hmax) hz₂
  split_ifs with h1 h2 h2
  · exact hd1.trans (by linarith)
  · have hlt := not_le.mp h2; have hgap : a' - b' < 2 * δ := by linarith
    have h1lo : b' ≤ z'₁ := min_eq_right hlt.le ▸ hz'₁.1
    have h1hi : z'₁ ≤ a' := max_eq_left hlt.le ▸ hz'₁.2
    have h2lo : b' ≤ max (min a' b') (min z₂ (max a' b')) :=
      (min_eq_right hlt.le).symm.le.trans (le_max_left _ _)
    have h2hi : max (min a' b') (min z₂ (max a' b')) ≤ a' :=
      (max_le min_le_max (min_le_right _ _)).trans (max_eq_left hlt.le).le
    have hcross : |z'₁ - max (min a' b') (min z₂ (max a' b'))| ≤ 2 * δ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have htri := abs_add_le
      (max (min a b) (min z'₁ (max a b)) - z'₁) (z'₁ - max (min a' b') (min z₂ (max a' b')))
    rw [sub_add_sub_cancel] at htri; linarith
  · have hlt := not_le.mp h1; have hgap : a - b < 2 * δ := by linarith
    have h2lo : b ≤ z₂ := min_eq_right hlt.le ▸ hz₂.1
    have h2hi : z₂ ≤ a := max_eq_left hlt.le ▸ hz₂.2
    have h1lo : b ≤ max (min a b) (min z'₁ (max a b)) :=
      (min_eq_right hlt.le).symm.le.trans (le_max_left _ _)
    have h1hi : max (min a b) (min z'₁ (max a b)) ≤ a :=
      (max_le min_le_max (min_le_right _ _)).trans (max_eq_left hlt.le).le
    have hcross : |z₂ - max (min a b) (min z'₁ (max a b))| ≤ 2 * δ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have htri := abs_add_le
      (z₂ - max (min a b) (min z'₁ (max a b))) (max (min a b) (min z'₁ (max a b)) - z'₁)
    rw [sub_add_sub_cancel] at htri; linarith
  · exact (abs_sub_comm _ z₂ ▸ hd2).trans (by linarith)

private lemma splice_approx_of_dist_lt {m n_p : ℕ} {a b a' b' : Fin m ⊕ Fin n_p → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (ha : dist a a' < δ) (hb : dist b b' < δ) :
    ∀ z'₁ ∈ tightBox a' b', ∃ z₁ ∈ tightBox a b,
      ∀ z₂ ∈ tightBox a b, ∃ z'₂ ∈ tightBox a' b',
        dist (tightSplice a b z₁ z₂) (tightSplice a' b' z'₁ z'₂) ≤ 3 * δ := by
  intro z'₁ hz'₁
  refine ⟨fun k ↦ max (min (a k) (b k)) (min (z'₁ k) (max (a k) (b k))),
    ⟨fun _ ↦ le_max_left _ _, fun _ ↦ max_le min_le_max (min_le_right _ _)⟩,
    fun z₂ hz₂ ↦ ⟨fun k ↦ max (min (a' k) (b' k)) (min (z₂ k) (max (a' k) (b' k))),
      ⟨fun _ ↦ le_max_left _ _, fun _ ↦ max_le min_le_max (min_le_right _ _)⟩,
      (dist_pi_le_iff (by linarith)).2 fun k ↦ Real.dist_eq _ _ ▸ scalar_splice_dist
        ((dist_le_pi_dist a a' k).trans_lt ha) ((dist_le_pi_dist b b' k).trans_lt hb)
        ⟨hz'₁.1 k, hz'₁.2 k⟩ ⟨hz₂.1 k, hz₂.2 k⟩⟩⟩

/-- Global continuity of `Dynamics.tightDecompFun f` for continuous `f`. -/
theorem continuous_tightDecompFun
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2)) :
    Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_p → ℝ) × (Fin n_u → ℝ) ×
          (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦
        tightDecompFun f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun ⟨x₁₀, p₁₀, u₀, x₂₀, p₂₀⟩ ↦ ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  let a₀ := Sum.elim x₁₀ p₁₀; let b₀ := Sum.elim x₂₀ p₂₀
  let Kz := Set.Icc (fun k ↦ min (a₀ k) (b₀ k) - 1) (fun k ↦ max (a₀ k) (b₀ k) + 1)
  let Ku := Set.Icc (fun j ↦ u₀ j - 1) (fun j ↦ u₀ j + 1)
  have huc : UniformContinuousOn
      (fun p : (Fin n_x ⊕ Fin n_p → ℝ) × (Fin n_u → ℝ) ↦
        f (p.1 ∘ Sum.inl) p.2 (p.1 ∘ Sum.inr) i) (Kz ×ˢ Ku) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_eval_sum hf i).continuousOn
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min 1 (η / 4), lt_min zero_lt_one (by linarith), ?_⟩
  rintro ⟨x₁, p₁, u, x₂, p₂⟩ hdist; set δ : ℝ := min 1 (η / 4)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le_one : δ ≤ 1 := min_le_left 1 (η / 4)
  have hδ_lt_η : δ < η := (min_le_right 1 (η / 4)).trans_lt (by linarith)
  have h3δ_lt_η : 3 * δ < η := by linarith [min_le_right 1 (η / 4)]
  simp only [Prod.dist_eq, max_lt_iff] at hdist
  rcases hdist with ⟨hx₁_d, hp₁_d, hu_d, hx₂_d, hp₂_d⟩
  let a := Sum.elim x₁ p₁; let b := Sum.elim x₂ p₂
  have ha_d : dist a a₀ < δ := (dist_pi_lt_iff hδ_pos).2 fun k ↦ by
    rcases k with j | l <;> [exact (dist_le_pi_dist x₁ x₁₀ j).trans_lt hx₁_d;
      exact (dist_le_pi_dist p₁ p₁₀ l).trans_lt hp₁_d]
  have hb_d : dist b b₀ < δ := (dist_pi_lt_iff hδ_pos).2 fun k ↦ by
    rcases k with j | l <;> [exact (dist_le_pi_dist x₂ x₂₀ j).trans_lt hx₂_d;
      exact (dist_le_pi_dist p₂ p₂₀ l).trans_lt hp₂_d]
  have hbox_sub : ∀ c d : Fin n_x ⊕ Fin n_p → ℝ,
      dist c a₀ < 1 → dist d b₀ < 1 → tightBox c d ⊆ Kz := fun c d hc hd z hz ↦
    ⟨fun k ↦ (le_min
        (by linarith [min_le_left (a₀ k) (b₀ k),
          (abs_lt.mp ((dist_le_pi_dist c a₀ k).trans_lt hc)).1])
        (by linarith [min_le_right (a₀ k) (b₀ k),
          (abs_lt.mp ((dist_le_pi_dist d b₀ k).trans_lt hd)).1])).trans (hz.1 k),
     fun k ↦ (hz.2 k).trans (max_le
        (by linarith [le_max_left (a₀ k) (b₀ k),
          (abs_lt.mp ((dist_le_pi_dist c a₀ k).trans_lt hc)).2])
        (by linarith [le_max_right (a₀ k) (b₀ k),
          (abs_lt.mp ((dist_le_pi_dist d b₀ k).trans_lt hd)).2]))⟩
  have hB0 : tightBox a₀ b₀ ⊆ Kz := hbox_sub a₀ b₀ (by simp) (by simp)
  have hB : tightBox a b ⊆ Kz := hbox_sub a b (ha_d.trans_le hδ_le_one) (hb_d.trans_le hδ_le_one)
  have hu0_mem : u₀ ∈ Ku := ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  have hu_mem : u ∈ Ku := ⟨fun j ↦ by
      linarith [(abs_lt.mp ((dist_le_pi_dist u u₀ j).trans_lt (hu_d.trans_le hδ_le_one))).1],
    fun j ↦ by
      linarith [(abs_lt.mp ((dist_le_pi_dist u u₀ j).trans_lt (hu_d.trans_le hδ_le_one))).2]⟩
  have hdir : ∀ (c d c' d' : Fin n_x ⊕ Fin n_p → ℝ) (v v' : Fin n_u → ℝ),
      dist c c' < δ → dist d d' < δ → dist v v' < δ →
      tightBox c d ⊆ Kz → tightBox c' d' ⊆ Kz → v ∈ Ku → v' ∈ Ku →
      tightDecompFun f (c ∘ Sum.inl) (c ∘ Sum.inr) v (d ∘ Sum.inl) (d ∘ Sum.inr) i ≤
        tightDecompFun f (c' ∘ Sum.inl) (c' ∘ Sum.inr) v'
          (d' ∘ Sum.inl) (d' ∘ Sum.inr) i + ε / 2 := by
    intro c d c' d' v v' hcc hdd hvv hcd hcd' hv hv'
    refine tightDecomp_le_add_of_splice_bound hf c d c' d' v v' i (ε / 2) fun z'₁ hz'₁ ↦ ?_
    obtain ⟨z₁, hz₁, hz₂_prop⟩ := splice_approx_of_dist_lt hδ_pos hcc hdd z'₁ hz'₁
    refine ⟨z₁, hz₁, fun z₂ hz₂ ↦ ?_⟩; obtain ⟨z'₂, hz'₂, hds⟩ := hz₂_prop z₂ hz₂
    have habs := hη_uc (tightSplice c d z₁ z₂, v) ⟨hcd (tightSplice_mem_tightBox hz₁ hz₂), hv⟩
      (tightSplice c' d' z'₁ z'₂, v') ⟨hcd' (tightSplice_mem_tightBox hz'₁ hz'₂), hv'⟩
      (max_lt (lt_of_le_of_lt hds h3δ_lt_η) (hvv.trans hδ_lt_η))
    rw [Real.dist_eq] at habs; exact ⟨z'₂, hz'₂, (sub_lt_iff_lt_add'.mp (abs_lt.mp habs).2).le⟩
  have h1 := hdir a b a₀ b₀ u u₀ ha_d hb_d hu_d hB hB0 hu_mem hu0_mem
  have h2 := hdir a₀ b₀ a b u₀ u
    (dist_comm a a₀ ▸ ha_d) (dist_comm b b₀ ▸ hb_d) (dist_comm u u₀ ▸ hu_d)
    hB0 hB hu0_mem hu_mem
  change tightDecompFun f x₁ p₁ u x₂ p₂ i ≤ tightDecompFun f x₁₀ p₁₀ u₀ x₂₀ p₂₀ i + ε / 2 at h1
  change tightDecompFun f x₁₀ p₁₀ u₀ x₂₀ p₂₀ i ≤ tightDecompFun f x₁ p₁ u x₂ p₂ i + ε / 2 at h2
  dsimp only; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Monotonicity of `Dynamics.tightDecompFun f` in the left arguments `(x₁, p₁)`. -/
theorem tightDecompFun_mono_left
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2))
    {x₁ x₁' x₂ : Fin n_x → ℝ} (hx : x₁ ≤ x₁')
    {p₁ p₁' p₂ : Fin n_p → ℝ} (hp : p₁ ≤ p₁') (u : Fin n_u → ℝ) :
    tightDecompFun f x₁ p₁ u x₂ p₂ ≤ tightDecompFun f x₁' p₁' u x₂ p₂ := by
  intro i; let a := Sum.elim x₁ p₁; let a' := Sum.elim x₁' p₁'; let b := Sum.elim x₂ p₂
  have haa' : a ≤ a' := by rintro (j | l) <;> simp [a, a', hx _, hp _]
  refine (tightDecomp_le_add_of_splice_bound hf a b a' b u u i 0 ?_).trans_eq (add_zero _)
  intro z'₁ hz'₁; let z₁ : Fin n_x ⊕ Fin n_p → ℝ := fun k ↦ if a' k ≤ b k then z'₁ k else b k
  have hz₁ : z₁ ∈ tightBox a b :=
    ⟨fun k ↦ by dsimp [z₁]; split_ifs <;>
        [exact (min_le_min (haa' k) le_rfl).trans (hz'₁.1 k); exact min_le_right _ _],
     fun k ↦ by dsimp [z₁]; split_ifs with h <;>
        [exact ((hz'₁.2 k).trans (max_eq_right h).le).trans (le_max_right _ _);
         exact le_max_right _ _]⟩
  refine ⟨z₁, hz₁, fun z₂ hz₂ ↦ ?_⟩
  let z'₂ : Fin n_x ⊕ Fin n_p → ℝ := fun k ↦ if a k ≤ b k then b k else z₂ k
  have hz'₂ : z'₂ ∈ tightBox a' b := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> dsimp [z'₂] <;> split_ifs with h
    · exact min_le_right _ _
    · have h1 : min (a' k) (b k) = b k := min_eq_right ((not_le.mp h).le.trans (haa' k))
      have h2 : min (a k) (b k) = b k := min_eq_right (not_le.mp h).le
      rw [h1, ← h2]; exact hz₂.1 k
    · exact le_max_right _ _
    · exact (hz₂.2 k).trans (max_le_max (haa' k) le_rfl)
  have hsp : tightSplice a b z₁ z₂ = tightSplice a' b z'₁ z'₂ := by
    ext k; dsimp [tightSplice, z₁, z'₂]; split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd ((haa' k).trans h2) h1
  exact ⟨z'₂, hz'₂, by rw [hsp, add_zero]⟩

/-- Antitonicity of `Dynamics.tightDecompFun f` in the right arguments `(x₂, p₂)`. -/
theorem tightDecompFun_anti_right
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2))
    {x₁ x₂ x₂' : Fin n_x → ℝ} (hx : x₂ ≤ x₂')
    {p₁ p₂ p₂' : Fin n_p → ℝ} (hp : p₂ ≤ p₂') (u : Fin n_u → ℝ) :
    tightDecompFun f x₁ p₁ u x₂' p₂' ≤ tightDecompFun f x₁ p₁ u x₂ p₂ := by
  intro i; let a := Sum.elim x₁ p₁; let b := Sum.elim x₂ p₂; let b' := Sum.elim x₂' p₂'
  have hbb' : b ≤ b' := by rintro (j | l) <;> simp [b, b', hx _, hp _]
  refine (tightDecomp_le_add_of_splice_bound hf a b' a b u u i 0 ?_).trans_eq (add_zero _)
  intro z₁ hz₁; let z'₁ : Fin n_x ⊕ Fin n_p → ℝ := fun k ↦ if a k ≤ b k then z₁ k else a k
  have hz'₁ : z'₁ ∈ tightBox a b' := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> dsimp [z'₁] <;> split_ifs with h
    · have h1 : min (a k) (b' k) = a k := min_eq_left (h.trans (hbb' k))
      have h2 : min (a k) (b k) = a k := min_eq_left h
      rw [h1, ← h2]; exact hz₁.1 k
    · exact min_le_left _ _
    · exact (hz₁.2 k).trans (max_le_max le_rfl (hbb' k))
    · exact le_max_left _ _
  refine ⟨z'₁, hz'₁, fun z'₂ hz'₂ ↦ ?_⟩
  let z₂ : Fin n_x ⊕ Fin n_p → ℝ := fun k ↦ if a k ≤ b' k then a k else z'₂ k
  have hz₂ : z₂ ∈ tightBox a b :=
    ⟨fun k ↦ by dsimp [z₂]; split_ifs <;>
        [exact min_le_left _ _; exact (min_le_min le_rfl (hbb' k)).trans (hz'₂.1 k)],
     fun k ↦ by dsimp [z₂]; split_ifs with h <;>
        [exact le_max_left _ _;
         exact ((hz'₂.2 k).trans (max_eq_left (not_le.mp h).le).le).trans (le_max_left _ _)]⟩
  have hsp : tightSplice a b' z'₁ z'₂ = tightSplice a b z₁ z₂ := by
    ext k; dsimp [tightSplice, z'₁, z₂]; split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd (h2.trans (hbb' k)) h1
  exact ⟨z₂, hz₂, by rw [hsp, add_zero]⟩

/-- For any continuous map `f`, `Dynamics.tightDecompFun f` is a decomposition function for `f`
on arbitrary sets `(𝕏, 𝕌, ℙ)`. -/
theorem isDecompositionFun_tightDecompFun
    (hf : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f q.1 q.2.1 q.2.2))
    (𝕏 : Set (Fin n_x → ℝ)) (𝕌 : Set (Fin n_u → ℝ)) (ℙ : Set (Fin n_p → ℝ)) :
    IsDecompositionFun f (tightDecompFun f) 𝕏 𝕌 ℙ := by
  refine isDecompositionFun_iff.2 ⟨(continuous_tightDecompFun hf).continuousOn, ?_, ?_, ?_⟩
  · intro u _ x _ p _; ext i
    rw [tightDecompFun_eq_sInf_of_le f le_rfl le_rfl u i, Set.Icc_self, Set.Icc_self,
      Set.singleton_prod_singleton, Set.image_singleton, csInf_singleton]
  · intro x₁ _ x₁' _ x₂ _ hx p₁ _ p₁' _ p₂ _ hp u _
    exact tightDecompFun_mono_left hf hx hp u
  · intro x₁ _ x₂ _ x₂' _ hx p₁ _ p₂ _ p₂' _ hp u _
    exact tightDecompFun_anti_right hf hx hp u

/-! ### 2. Tightness Optimality and Termwise Sum Relaxations -/

/-- Lower-endpoint optimality of `Dynamics.tightDecompFun`: for any decomposition function `d` of
`f` on `(𝕏, 𝕌, ℙ)` and comparable endpoints `x₁ ≤ x₂`, `p₁ ≤ p₂`, `d x₁ p₁ u x₂ p₂` lies below
`tightDecompFun f x₁ p₁ u x₂ p₂`. -/
theorem le_tightDecompFun_of_le
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ)
    {x₁ x₂ : Fin n_x → ℝ} {p₁ p₂ : Fin n_p → ℝ} {u : Fin n_u → ℝ}
    (hx : x₁ ≤ x₂) (hp : p₁ ≤ p₂)
    (h𝕏 : Set.Icc x₁ x₂ ⊆ 𝕏) (hℙ : Set.Icc p₁ p₂ ⊆ ℙ) (hu : u ∈ 𝕌) :
    d x₁ p₁ u x₂ p₂ ≤ tightDecompFun f x₁ p₁ u x₂ p₂ := by
  intro i
  rw [tightDecompFun_eq_sInf_of_le f hx hp u i]
  have hne : (Set.Icc x₁ x₂ ×ˢ Set.Icc p₁ p₂).Nonempty :=
    ⟨(x₁, p₁), Set.left_mem_Icc.mpr hx, Set.left_mem_Icc.mpr hp⟩
  refine le_csInf (hne.image _) ?_
  rintro y ⟨⟨x, p⟩, ⟨hx_mem, hp_mem⟩, rfl⟩
  exact (apply_mem_Icc_of_isDecompositionFun hd h𝕏 hℙ hx_mem hu hp_mem).1 i

/-- Upper-endpoint optimality of `Dynamics.tightDecompFun`: for any decomposition function `d` of
`f` on `(𝕏, 𝕌, ℙ)` and comparable endpoints `x₂ ≤ x₁`, `p₂ ≤ p₁`, `tightDecompFun f x₁ p₁ u x₂ p₂`
lies below `d x₁ p₁ u x₂ p₂`. -/
theorem tightDecompFun_le_of_le
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ)
    {x₁ x₂ : Fin n_x → ℝ} {p₁ p₂ : Fin n_p → ℝ} {u : Fin n_u → ℝ}
    (hx : x₂ ≤ x₁) (hp : p₂ ≤ p₁)
    (h𝕏 : Set.Icc x₂ x₁ ⊆ 𝕏) (hℙ : Set.Icc p₂ p₁ ⊆ ℙ) (hu : u ∈ 𝕌) :
    tightDecompFun f x₁ p₁ u x₂ p₂ ≤ d x₁ p₁ u x₂ p₂ := by
  intro i
  rw [tightDecompFun_eq_sSup_of_le f hx hp u i]
  have hne : (Set.Icc x₂ x₁ ×ˢ Set.Icc p₂ p₁).Nonempty :=
    ⟨(x₂, p₂), Set.left_mem_Icc.mpr hx, Set.left_mem_Icc.mpr hp⟩
  refine csSup_le (hne.image _) ?_
  rintro y ⟨⟨x, p⟩, ⟨hx_mem, hp_mem⟩, rfl⟩
  exact (apply_mem_Icc_of_isDecompositionFun hd h𝕏 hℙ hx_mem hu hp_mem).2 i

/-- `Dynamics.tightDecompFun` produces the tightest hyperrectangular outer approximation among all
decomposition functions for `f`. -/
theorem Icc_tightDecompFun_subset_of_isDecompositionFun
    {d : (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_u → ℝ) →
      (Fin n_x → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {ℙ : Set (Fin n_p → ℝ)}
    (hd : IsDecompositionFun f d 𝕏 𝕌 ℙ)
    {xL xU : Fin n_x → ℝ} {pL pU : Fin n_p → ℝ} {u : Fin n_u → ℝ}
    (hx : xL ≤ xU) (hp : pL ≤ pU)
    (h𝕏 : Set.Icc xL xU ⊆ 𝕏) (hℙ : Set.Icc pL pU ⊆ ℙ) (hu : u ∈ 𝕌) :
    Set.Icc (tightDecompFun f xL pL u xU pU) (tightDecompFun f xU pU u xL pL) ⊆
      Set.Icc (d xL pL u xU pU) (d xU pU u xL pL) :=
  Set.Icc_subset_Icc (le_tightDecompFun_of_le hd hx hp h𝕏 hℙ hu)
    (tightDecompFun_le_of_le hd hx hp h𝕏 hℙ hu)

/-- Superadditivity of tight minimax decomposition functions on lower comparable endpoints
`x₁ ≤ x₂`, `p₁ ≤ p₂`. -/
theorem tightDecompFun_add_le
    {f₁ f₂ : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    (hf₁ : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f₁ q.1 q.2.1 q.2.2))
    (hf₂ : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f₂ q.1 q.2.1 q.2.2))
    {x₁ x₂ : Fin n_x → ℝ} (hx : x₁ ≤ x₂)
    {p₁ p₂ : Fin n_p → ℝ} (hp : p₁ ≤ p₂) (u : Fin n_u → ℝ) :
    tightDecompFun f₁ x₁ p₁ u x₂ p₂ + tightDecompFun f₂ x₁ p₁ u x₂ p₂ ≤
      tightDecompFun (fun x u p ↦ f₁ x u p + f₂ x u p) x₁ p₁ u x₂ p₂ := by
  intro i; simp only [Pi.add_apply, tightDecompFun_eq_sInf_of_le f₁ hx hp u i,
    tightDecompFun_eq_sInf_of_le f₂ hx hp u i,
    tightDecompFun_eq_sInf_of_le (fun x u p ↦ f₁ x u p + f₂ x u p) hx hp u i]
  let S : Set ((Fin n_x → ℝ) × (Fin n_p → ℝ)) := Set.Icc x₁ x₂ ×ˢ Set.Icc p₁ p₂
  have hS_ne : S.Nonempty := ⟨(x₁, p₁), Set.left_mem_Icc.mpr hx, Set.left_mem_Icc.mpr hp⟩
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcu : Continuous (fun _ : (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ u) := continuous_const
  have hbdd₁ := hS_comp.bddBelow_image ((continuous_apply i).comp
    (hf₁.comp (continuous_fst.prodMk (hcu.prodMk continuous_snd)))).continuousOn
  have hbdd₂ := hS_comp.bddBelow_image ((continuous_apply i).comp
    (hf₂.comp (continuous_fst.prodMk (hcu.prodMk continuous_snd)))).continuousOn
  refine le_csInf (hS_ne.image _) ?_; rintro y ⟨q, hq, rfl⟩
  exact add_le_add (csInf_le hbdd₁ ⟨q, hq, rfl⟩) (csInf_le hbdd₂ ⟨q, hq, rfl⟩)

/-- Subadditivity of tight minimax decomposition functions on upper comparable endpoints
`x₂ ≤ x₁`, `p₂ ≤ p₁`. -/
theorem le_tightDecompFun_add
    {f₁ f₂ : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_p → ℝ) → (Fin n_y → ℝ)}
    (hf₁ : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f₁ q.1 q.2.1 q.2.2))
    (hf₂ : Continuous
      (fun q : (Fin n_x → ℝ) × (Fin n_u → ℝ) × (Fin n_p → ℝ) ↦ f₂ q.1 q.2.1 q.2.2))
    {x₁ x₂ : Fin n_x → ℝ} (hx : x₂ ≤ x₁)
    {p₁ p₂ : Fin n_p → ℝ} (hp : p₂ ≤ p₁) (u : Fin n_u → ℝ) :
    tightDecompFun (fun x u p ↦ f₁ x u p + f₂ x u p) x₁ p₁ u x₂ p₂ ≤
      tightDecompFun f₁ x₁ p₁ u x₂ p₂ + tightDecompFun f₂ x₁ p₁ u x₂ p₂ := by
  intro i; simp only [Pi.add_apply, tightDecompFun_eq_sSup_of_le f₁ hx hp u i,
    tightDecompFun_eq_sSup_of_le f₂ hx hp u i,
    tightDecompFun_eq_sSup_of_le (fun x u p ↦ f₁ x u p + f₂ x u p) hx hp u i]
  let S : Set ((Fin n_x → ℝ) × (Fin n_p → ℝ)) := Set.Icc x₂ x₁ ×ˢ Set.Icc p₂ p₁
  have hS_ne : S.Nonempty := ⟨(x₂, p₂), Set.left_mem_Icc.mpr hx, Set.left_mem_Icc.mpr hp⟩
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcu : Continuous (fun _ : (Fin n_x → ℝ) × (Fin n_p → ℝ) ↦ u) := continuous_const
  have hbdd₁ := hS_comp.bddAbove_image ((continuous_apply i).comp
    (hf₁.comp (continuous_fst.prodMk (hcu.prodMk continuous_snd)))).continuousOn
  have hbdd₂ := hS_comp.bddAbove_image ((continuous_apply i).comp
    (hf₂.comp (continuous_fst.prodMk (hcu.prodMk continuous_snd)))).continuousOn
  refine csSup_le (hS_ne.image _) ?_; rintro y ⟨q, hq, rfl⟩
  exact add_le_add (le_csSup hbdd₁ ⟨q, hq, rfl⟩) (le_csSup hbdd₂ ⟨q, hq, rfl⟩)

end TightDecomposition

end Dynamics
