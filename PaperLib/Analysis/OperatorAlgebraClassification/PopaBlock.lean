module

public import PaperLib.Analysis.OperatorAlgebraClassification.ProjectionPartition

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Order.Zorn

/-!
# Quantized Matrix Blocks and Popa's Convex Barrier

This module develops the abstract $C^*$-algebraic machinery for Popa's exhaustion method:
scaled pullback states along nonunital $*$-homomorphisms, Popa's convex barrier function
$g(t) = \alpha ((1 - t)^{-4} - 1)$, quantized finite-dimensional matrix blocks `PopaBlock`,
and abstract $L^2$-error bounds for lifting blocks from corners and summing orthogonal blocks.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section AbstractPullback

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

lemma nu_map_mul (ι : A →⋆ₙₐ[ℂ] B) (x y : A) : ι (x * y) = ι x * ι y := map_mul ι x y

lemma nu_map_star (ι : A →⋆ₙₐ[ℂ] B) (x : A) : ι (star x) = star (ι x) := map_star ι x

lemma nu_map_smul (ι : A →⋆ₙₐ[ℂ] B) (c : ℂ) (x : A) : ι (c • x) = c • ι x := map_smul ι c x

lemma nu_map_zero (ι : A →⋆ₙₐ[ℂ] B) : ι 0 = 0 := map_zero ι

lemma nu_map_neg (ι : A →⋆ₙₐ[ℂ] B) (x : A) : ι (-x) = -ι x := map_neg ι x

lemma nu_map_sub (ι : A →⋆ₙₐ[ℂ] B) (x y : A) : ι (x - y) = ι x - ι y := map_sub ι x y

lemma nu_map_sum {α : Type*} (ι : A →⋆ₙₐ[ℂ] B) (s : Finset α) (f : α → A) :
    ι (∑ i ∈ s, f i) = ∑ i ∈ s, ι (f i) := map_sum ι f s

lemma norm_le_one_of_isStarProjection {C : Type*} [CStarAlgebra C] {p : C}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have h1 := CStarRing.norm_star_mul_self (x := p)
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h1
  nlinarith [norm_nonneg p]

lemma norm_le_one_of_star_mul_self_eq_one {C : Type*} [CStarAlgebra C] {u : C}
    (hu : star u * u = 1) : ‖u‖ ≤ 1 := by
  have h1 : ‖(1 : C)‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := (1 : C))
    rw [star_one, one_mul] at h
    nlinarith [norm_nonneg (1 : C)]
  have h2 := CStarRing.norm_star_mul_self (x := u)
  rw [hu] at h2
  nlinarith [norm_nonneg u]

lemma star_mul_self_le_one_of_norm_le_one {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {x : C} (hx : ‖x‖ ≤ 1) : star x * x ≤ 1 := by
  have h1 : ‖star x * x‖ ≤ 1 := by rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg x]
  simpa using (CStarAlgebra.norm_le_iff_le_algebraMap (star x * x) zero_le_one
    (star_mul_self_nonneg x)).mp h1

lemma norm_sq_le_add_three_mul {E : Type*} [SeminormedAddCommGroup E] {x y : E} {δ : ℝ}
    (hx : ‖x‖ ≤ 1) (hd : ‖y - x‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + 3 * δ := by
  have hδ_nn : 0 ≤ δ := (norm_nonneg (y - x)).trans hd
  have htri : ‖y‖ ≤ ‖x‖ + δ := by
    have := norm_add_le x (y - x); rw [add_sub_cancel] at this; linarith
  nlinarith [norm_nonneg x, norm_nonneg y, mul_le_mul_of_nonneg_right hx hδ_nn,
    mul_le_mul_of_nonneg_right hδ hδ_nn]

lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htri := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

/-- Pullback of a positive linear functional along a nonunital $*$-homomorphism, scaled by a
nonnegative real constant. -/
noncomputable def scaledPullbackState [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) (ι : A →⋆ₙₐ[ℂ] B) {c : ℝ}
    (hc : 0 ≤ c) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ (c : ℂ) * τ (ι x)
      map_add' := fun x y ↦ by rw [map_add, map_add, mul_add]
      map_smul' := fun r x ↦ by
        rw [map_smul, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]; ring }
    (fun x hx ↦ mul_nonneg (Complex.nonneg_iff.mpr ⟨by simp [hc], rfl⟩)
      (map_nonneg τ (map_nonneg ι hx)))

@[simp]
lemma scaledPullbackState_apply [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) (ι : A →⋆ₙₐ[ℂ] B) {c : ℝ}
    (hc : 0 ≤ c) (x : A) :
    scaledPullbackState τ ι hc x = (c : ℂ) * τ (ι x) := rfl

lemma scaledPullbackState_re [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) (ι : A →⋆ₙₐ[ℂ] B) {c : ℝ}
    (hc : 0 ≤ c) (x : A) :
    (scaledPullbackState τ ι hc x).re = c * (τ (ι x)).re := by
  rw [scaledPullbackState_apply, Complex.re_ofReal_mul]

lemma scaledPullbackState_norm_sq {C D : Type*}
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (τ : D →ₚ[ℂ] ℂ) (ι : C →⋆ₙₐ[ℂ] D) {c : ℝ} (hc : 0 ≤ c) (x : C) :
    ‖(scaledPullbackState τ ι hc).toGNS x‖ ^ 2 = c * ‖τ.toGNS (ι x)‖ ^ 2 := by
  rw [norm_toGNS_sq_eq_re, norm_toGNS_sq_eq_re, scaledPullbackState_re, map_mul ι, map_star ι]

lemma corner_defect_eq {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]
    (ι : D →⋆ₙₐ[ℂ] C) {P Q u : C} {X : D}
    (hPp : IsStarProjection P) (hQp : IsStarProjection Q) (hPQ1 : P + Q = 1)
    (hu : star u * u = 1) (hι1 : ι 1 = Q) (hιX : ι X = Q * u * Q) :
    ι (1 - star X * X) = star (P * u * Q) * (P * u * Q) := by
  have h1Q : 1 - Q = P := by rw [← hPQ1]; abel
  have hQ2 : Q * Q = Q := hQp.isIdempotentElem.eq
  have hP2 : P * P = P := hPp.isIdempotentElem.eq
  rw [nu_map_sub ι, hι1, nu_map_mul ι, nu_map_star ι, hιX, star_mul, star_mul,
    hQp.isSelfAdjoint.star_eq]
  calc Q - Q * (star u * Q) * (Q * u * Q)
      = Q - Q * star u * (Q * Q) * u * Q := by simp only [mul_assoc]
    _ = Q * (star u * u) * Q - Q * star u * Q * u * Q := by rw [hQ2, hu, mul_one, hQ2]
    _ = Q * star u * (1 - Q) * u * Q := by noncomm_ring
    _ = Q * star u * (P * P) * u * Q := by rw [h1Q, hP2]
    _ = Q * (star u * P) * (P * u * Q) := by simp only [mul_assoc]
    _ = star (P * u * Q) * (P * u * Q) := by
        rw [star_mul, star_mul, hPp.isSelfAdjoint.star_eq, hQp.isSelfAdjoint.star_eq]

end AbstractPullback

section BarrierAndChain

/-- Popa's convex barrier function $g(t) = \alpha ((1 - t)^{-4} - 1)$ on $[0, 1)$. -/
noncomputable def popaBarrier (α t : ℝ) : ℝ := α * ((1 - t)⁻¹ ^ 4 - 1)

@[simp]
lemma popaBarrier_zero (α : ℝ) : popaBarrier α 0 = 0 := by
  dsimp only [popaBarrier]; norm_num

lemma popaBarrier_mono {α t₁ t₂ : ℝ} (hα : 0 ≤ α) (_ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) (ht₂ : t₂ < 1) :
    popaBarrier α t₁ ≤ popaBarrier α t₂ := by
  dsimp only [popaBarrier]
  have h1 : 0 < 1 - t₂ := by linarith
  have h2 : 1 - t₂ ≤ 1 - t₁ := by linarith
  have hinv : (1 - t₁)⁻¹ ≤ (1 - t₂)⁻¹ := inv_anti₀ h1 h2
  have hpow : (1 - t₁)⁻¹ ^ 4 ≤ (1 - t₂)⁻¹ ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv 4
  nlinarith

lemma popaBarrier_step {α t s : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hs : 0 < s) (hts : t + s < 1) :
    (3 * popaBarrier α t / (1 - t) + α) * s ≤ popaBarrier α (t + s) - popaBarrier α t := by
  set a : ℝ := (1 - t)⁻¹
  set b : ℝ := (1 - (t + s))⁻¹
  have h1t : 0 < 1 - t := by linarith
  have h1ts : 0 < 1 - (t + s) := by linarith
  have ha_ge1 : 1 ≤ a := (one_le_inv₀ h1t).mpr (by linarith)
  have hab : a ≤ b := inv_anti₀ h1ts (by linarith)
  have hba : b - a = s * a * b := by
    dsimp only [a, b]
    field_simp [h1t.ne', h1ts.ne']
    ring
  have hba_ge : s * a ^ 2 ≤ b - a := by
    rw [hba]
    have h1 : 0 ≤ s * a := mul_nonneg hs.le (by linarith)
    nlinarith
  have hpow_ge : 4 * a ^ 3 ≤ b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by
    have h1 : a ^ 2 ≤ b ^ 2 := by nlinarith
    have h2 : a ^ 3 ≤ b ^ 3 := by nlinarith
    nlinarith
  have hdiff_ge : 4 * α * a ^ 5 * s ≤ popaBarrier α (t + s) - popaBarrier α t := by
    have hfact : popaBarrier α (t + s) - popaBarrier α t =
        α * ((b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)) := by
      dsimp only [popaBarrier, a, b]; ring
    rw [hfact]
    have hprod : (s * a ^ 2) * (4 * a ^ 3) ≤
        (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) :=
      mul_le_mul hba_ge hpow_ge (by positivity) (by linarith)
    nlinarith
  have hlhs : 3 * popaBarrier α t / (1 - t) + α ≤ 4 * α * a ^ 5 := by
    have heq : 3 * popaBarrier α t / (1 - t) = 3 * α * a ^ 5 - 3 * α * a := by
      dsimp only [popaBarrier, a]; rw [div_eq_mul_inv]; ring
    rw [heq]
    have ha5 : 1 ≤ a ^ 5 := one_le_pow₀ ha_ge1
    nlinarith
  nlinarith

/-- If `c` is a nonempty chain of sets, any finset contained in `⋃₀ c` is contained in a single
member of `c`. -/
lemma exists_mem_chain_of_finset_subset_sUnion {α : Type*} {c : Set (Set α)}
    (hc_ne : c.Nonempty) (hch : IsChain (· ⊆ ·) c) (F : Finset α)
    (hF : (F : Set α) ⊆ ⋃₀ c) : ∃ S ∈ c, (F : Set α) ⊆ S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨S, hS⟩ := hc_ne
    exact ⟨S, hS, by simp⟩
  | @insert a F _ ih =>
    have hF' : (F : Set α) ⊆ ⋃₀ c := (Finset.coe_subset.mpr (Finset.subset_insert a F)).trans hF
    obtain ⟨S₁, hS₁, hFS₁⟩ := ih hF'
    have ha : a ∈ ⋃₀ c := hF (Finset.mem_coe.mpr (Finset.mem_insert_self a F))
    obtain ⟨S₂, hS₂, haS₂⟩ := ha
    rcases hch.total hS₁ hS₂ with h12 | h21
    · refine ⟨S₂, hS₂, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨haS₂, hFS₁.trans h12⟩
    · refine ⟨S₁, hS₁, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨h21 haS₂, hFS₁⟩

/-- Any finite subset of the union of a nonempty chain is realized in a single member of the chain
with identical real-valued sums. -/
lemma exists_finset_mem_chain_of_sUnion {α : Type*} {c : Set (Set α)}
    (hc_ne : c.Nonempty) (hch : IsChain (· ⊆ ·) c) (F : Finset (⋃₀ c : Set α)) :
    ∃ T ∈ c, ∃ FT : Finset T, ∀ (g : α → ℝ), ∑ x ∈ F, g x.val = ∑ x ∈ FT, g x.val := by
  classical
  let F_val : Finset α := F.image Subtype.val
  have hF_sub : (F_val : Set α) ⊆ ⋃₀ c := by
    intro x hx
    obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact β.property
  obtain ⟨T, hTc, hFT_sub⟩ := exists_mem_chain_of_finset_subset_sUnion hc_ne hch F_val hF_sub
  let emb : F → T := fun β ↦ ⟨β.val.val, hFT_sub (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨β.val, β.property, rfl⟩))⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  refine ⟨T, hTc, F.attach.map ⟨emb, hemb_inj⟩, fun g ↦ ?_⟩
  rw [Finset.sum_map]
  exact (Finset.sum_attach F (fun β : (⋃₀ c : Set α) ↦ g β.val)).symm

/-- Splitting a finite sum over `insert a₀ S` into a finite sum over `S` plus at most `g a₀`. -/
lemma finset_insert_split_sum {α : Type*} (S : Set α) (a₀ : α)
    (F' : Finset (insert a₀ S : Set α)) :
    ∃ F : Finset S, ∀ (g : α → ℝ), 0 ≤ g a₀ →
      ∑ x ∈ F', g x.val ≤ (∑ x ∈ F, g x.val) + g a₀ := by
  classical
  let S' : Set α := insert a₀ S
  let a₀' : S' := ⟨a₀, Set.mem_insert a₀ S⟩
  let F'_rest : Finset S' := F'.erase a₀'
  have hmem_S : ∀ x ∈ F'_rest, x.val ∈ S := fun x hx ↦ by
    rcases x.property with h | h
    · exact absurd (Subtype.ext h) (Finset.mem_erase.mp hx).1
    · exact h
  let f_emb : F'_rest ↪ S :=
    ⟨fun x ↦ ⟨x.val.val, hmem_S x.val x.property⟩,
      fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
  refine ⟨F'_rest.attach.map f_emb, fun g hg₀ ↦ ?_⟩
  have hsum : ∑ x ∈ F'_rest, g x.val = ∑ x ∈ F'_rest.attach.map f_emb, g x.val := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach F'_rest (fun x : S' ↦ g x.val)).symm
  by_cases hm : a₀' ∈ F'
  · rw [← Finset.add_sum_erase F' (fun x : S' ↦ g x.val) hm, hsum, add_comm]
  · have h1 : F'_rest = F' := Finset.erase_eq_of_notMem hm
    rw [← h1, hsum]; linarith

end BarrierAndChain

section AbstractCStar

variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- For a unitary `u ∈ C` and a projection `P ∈ C` with complement `Q = 1 - P`,
`‖P u Q‖₂² = ‖Q u P‖₂²`. -/
lemma norm_toGNS_proj_unitary_orth_eq {τ : C →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {P u : C} (hP : IsStarProjection P) (hu : star u * u = 1 ∧ u * star u = 1) :
    ‖τ.toGNS (P * u * (1 - P))‖ ^ 2 = ‖τ.toGNS ((1 - P) * u * P)‖ ^ 2 := by
  have hQ : IsStarProjection (1 - P) := hP.one_sub
  rw [norm_toGNS_sq_eq_re, norm_toGNS_sq_eq_re]
  congr 1
  rw [star_mul, star_mul, star_mul, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
  have hL : τ ((1 - P) * (star u * P) * (P * u * (1 - P))) = τ P - τ (star u * P * u * P) := by
    calc τ ((1 - P) * (star u * P) * (P * u * (1 - P)))
        = τ (((1 - P) * (1 - P)) * (star u * (P * P) * u)) := by
          rw [← mul_assoc _ (P * u), hτ.map_mul_comm _ (1 - P)]; simp only [mul_assoc]
      _ = τ ((1 - P) * (star u * P * u)) := by
          rw [hQ.isIdempotentElem.eq, hP.isIdempotentElem.eq]
      _ = τ (star u * P * u - P * (star u * P * u)) := by rw [sub_mul, one_mul]
      _ = τ (star u * P * u) - τ (P * (star u * P * u)) := map_sub τ _ _
      _ = τ P - τ (star u * P * u * P) := by
          rw [hτ.map_mul_comm (star u * P) u, ← mul_assoc, hu.2, one_mul,
            hτ.map_mul_comm P (star u * P * u)]
  have hR : τ (P * (star u * (1 - P)) * ((1 - P) * u * P)) = τ P - τ (star u * P * u * P) := by
    calc τ (P * (star u * (1 - P)) * ((1 - P) * u * P))
        = τ ((P * P) * (star u * ((1 - P) * (1 - P)) * u)) := by
          rw [← mul_assoc _ ((1 - P) * u), hτ.map_mul_comm _ P]; simp only [mul_assoc]
      _ = τ (P * (star u * (1 - P) * u)) := by
          rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]
      _ = τ (P * (star u * u - star u * P * u)) := by
          rw [mul_sub, mul_one, sub_mul]
      _ = τ (P - P * (star u * P * u)) := by rw [hu.1, mul_sub, mul_one]
      _ = τ P - τ (P * (star u * P * u)) := map_sub τ _ _
      _ = τ P - τ (star u * P * u * P) := by rw [hτ.map_mul_comm P (star u * P * u)]
  rw [hL, hR]

/-- A single quantized finite-dimensional matrix block `(p, k, e, b)` inside `A` for `m`
unitaries. -/
structure PopaBlock (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] (m : ℕ) where
  /-- Support projection of the block. -/
  p : A
  /-- Matrix size `k > 0`. -/
  k : ℕ
  /-- System of `k × k` matrix units summing to `p`. -/
  e : Fin k → Fin k → A
  /-- Approximants inside the span of `e` for each of the `m` unitaries. -/
  b : Fin m → A
  hp : IsStarProjection p
  hk : 0 < k
  he_star : ∀ r s, star (e r s) = e s r
  he_mul : ∀ r s t w, e r s * e t w = if s = t then e r w else 0
  he_sum : ∑ r : Fin k, e r r = p
  hb_span : ∀ j, ∃ c : Fin k → Fin k → ℂ, b j = ∑ r : Fin k, ∑ s : Fin k, c r s • e r s

lemma PopaBlock.p_mul_b {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {m : ℕ}
    (β : PopaBlock A m) (j : Fin m) : β.p * β.b j = β.b j := by
  obtain ⟨c, hc⟩ := β.hb_span j
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_smul_comm, ← β.he_sum, Finset.sum_mul, Finset.sum_eq_single r]
  · rw [β.he_mul r r r s]; simp only [↓reduceIte]
  · intro t _ htr; rw [β.he_mul t t r s]; simp only [htr, ↓reduceIte]
  · intro hr; exact absurd (Finset.mem_univ r) hr

lemma PopaBlock.b_mul_p {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {m : ℕ}
    (β : PopaBlock A m) (j : Fin m) : β.b j * β.p = β.b j := by
  obtain ⟨c, hc⟩ := β.hb_span j
  rw [hc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_mul_assoc, ← β.he_sum, Finset.mul_sum, Finset.sum_eq_single s]
  · rw [β.he_mul r s s s]; simp only [↓reduceIte]
  · intro t _ hts; rw [β.he_mul r s t t]; simp only [Ne.symm hts, ↓reduceIte]
  · intro hs; exact absurd (Finset.mem_univ s) hs

omit [StarOrderedRing C] in
lemma PopaBlock.diag_pos {τ : C →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) {m : ℕ}
    (β : PopaBlock C m) (hpos : 0 < (τ β.p).re) (r : Fin β.k) :
    0 < (τ (β.e r r)).re := by
  have heq : ∀ s : Fin β.k, τ (β.e s s) = τ (β.e r r) := fun s ↦ by
    have h1 : β.e s s = β.e s r * β.e r s := by rw [β.he_mul s r r s]; simp only [↓reduceIte]
    have h2 : β.e r r = β.e r s * β.e s r := by rw [β.he_mul r s s r]; simp only [↓reduceIte]
    rw [h1, hτ.map_mul_comm, ← h2]
  have hsum : (τ β.p).re = (β.k : ℝ) * (τ (β.e r r)).re := by
    rw [← β.he_sum, map_sum, Complex.re_sum]
    simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_posR : (0 : ℝ) < (β.k : ℝ) := Nat.cast_pos.mpr β.hk
  nlinarith

lemma PopaBlock.e_mul_e_eq_zero {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {m : ℕ}
    {β₁ β₂ : PopaBlock A m} (h0 : β₁.p * β₂.p = 0) (r s : Fin β₁.k) (t w : Fin β₂.k) :
    β₁.e r s * β₂.e t w = 0 := by
  have h1 : β₁.e r s * β₁.p = β₁.e r s := by
    rw [← β₁.he_sum, Finset.mul_sum, Finset.sum_eq_single s]
    · rw [β₁.he_mul r s s s]; simp only [↓reduceIte]
    · intro a _ has; rw [β₁.he_mul r s a a]; simp only [Ne.symm has, ↓reduceIte]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have h2 : β₂.p * β₂.e t w = β₂.e t w := by
    rw [← β₂.he_sum, Finset.sum_mul, Finset.sum_eq_single t]
    · rw [β₂.he_mul t t t w]; simp only [↓reduceIte]
    · intro a _ hat; rw [β₂.he_mul a a t w]; simp only [hat, ↓reduceIte]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  calc β₁.e r s * β₂.e t w = (β₁.e r s * β₁.p) * (β₂.p * β₂.e t w) := by rw [h1, h2]
    _ = β₁.e r s * (β₁.p * β₂.p) * β₂.e t w := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- Off-diagonal bound for a finite sum `P_F = ∑ β ∈ F, β.p` orthogonal to `Q`. -/
lemma popaBlock_offDiag_QuPF_le {τ : C →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {m : ℕ} (u : Fin m → C) {Q : C} (hQp : IsStarProjection Q)
    {S : Set (PopaBlock C m)} (F : Finset S)
    (hS_orth : S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0)
    (hQp0 : ∀ β ∈ F, Q * β.val.p = 0) :
    ∑ j : Fin m, ‖τ.toGNS (Q * u j * ∑ β ∈ F, β.val.p)‖ ^ 2 ≤
      ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 := by
  have hterm : ∀ j : Fin m,
      ‖τ.toGNS (Q * u j * ∑ β ∈ F, β.val.p)‖ ^ 2 ≤
        ∑ β ∈ F, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 := fun j ↦ by
    rw [norm_toGNS_sum_sq_right hτ F (fun β : S ↦ β.val.p) (fun β _ ↦ β.val.hp)
      (fun β₁ _ β₂ _ hne ↦ hS_orth β₁.property β₂.property (Subtype.coe_ne_coe.mpr hne)) (Q * u j)]
    refine Finset.sum_le_sum fun β hβ ↦ ?_
    have hQb : Q * β.val.b j = 0 := by
      rw [← β.val.p_mul_b j, ← mul_assoc, hQp0 β hβ, zero_mul]
    have heq : Q * u j * β.val.p = Q * (u j * β.val.p - β.val.b j) := by
      rw [mul_sub, hQb, sub_zero, mul_assoc]
    rw [heq]
    exact norm_toGNS_proj_mul_le τ hQp _
  calc ∑ j : Fin m, ‖τ.toGNS (Q * u j * ∑ β ∈ F, β.val.p)‖ ^ 2
      ≤ ∑ j : Fin m, ∑ β ∈ F, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 := Finset.sum_comm

/-- Perturbation bound replacing `P_F` by `P` in `‖Q u_j P‖₂²`. -/
lemma popaBlock_offDiag_step_le {τ : C →ₚ[ℂ] ℂ}
    {m : ℕ} (u : Fin m → C) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {P Q P_F : C} (hQp : IsStarProjection Q) (hPFp : IsStarProjection P_F)
    (hPF_le1 : (τ P_F).re ≤ 1)
    {δ₀ : ℝ} (hδ₀_le : δ₀ ≤ 1) (hdiff_norm : ‖τ.toGNS (P - P_F)‖ ≤ δ₀) (j : Fin m) :
    ‖τ.toGNS (Q * u j * P)‖ ^ 2 ≤ ‖τ.toGNS (Q * u j * P_F)‖ ^ 2 + 3 * δ₀ := by
  have hQ1 : ‖Q‖ ≤ 1 := norm_le_one_of_isStarProjection hQp
  have hu1 : ‖u j‖ ≤ 1 := norm_le_one_of_star_mul_self_eq_one (hu j).1
  have hQu_le : ‖Q * u j‖ ≤ 1 :=
    (norm_mul_le Q (u j)).trans (by nlinarith [norm_nonneg Q, norm_nonneg (u j)])
  have hd : ‖τ.toGNS (Q * u j * P) - τ.toGNS (Q * u j * P_F)‖ ≤ δ₀ := by
    rw [← map_sub τ.toGNS, ← mul_sub]
    calc ‖τ.toGNS (Q * u j * (P - P_F))‖
        ≤ ‖Q * u j‖ * ‖τ.toGNS (P - P_F)‖ := norm_toGNS_mul_le_left τ _ _
      _ ≤ 1 * δ₀ := mul_le_mul hQu_le hdiff_norm (norm_nonneg _) zero_le_one
      _ = δ₀ := one_mul _
  have hPF1 : ‖τ.toGNS (Q * u j * P_F)‖ ≤ 1 := by
    have h1 := norm_toGNS_mul_le_left τ (Q * u j) P_F
    have h2 : ‖τ.toGNS (Q * u j * P_F)‖ ^ 2 ≤ ‖Q * u j‖ ^ 2 * ‖τ.toGNS P_F‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2; rwa [mul_pow] at this
    rw [norm_toGNS_proj_sq τ hPFp] at h2
    have hPF_nn : 0 ≤ (τ P_F).re := by rw [← norm_toGNS_proj_sq τ hPFp]; exact sq_nonneg _
    have h3 : ‖Q * u j‖ ^ 2 * (τ P_F).re ≤ 1 ^ 2 * 1 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hQu_le 2) hPF_le1 hPF_nn (by positivity)
    nlinarith [norm_nonneg (τ.toGNS (Q * u j * P_F))]
  exact norm_sq_le_add_three_mul hPF1 hd hδ₀_le

/-- Combined $\delta$-approximation off-diagonal bound in an abstract $C^*$-algebra `C`. -/
lemma popaBlock_offDiag_delta_le {τ : C →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {m : ℕ} (u : Fin m → C) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {P Q : C} (hQp : IsStarProjection Q)
    {S : Set (PopaBlock C m)} (F : Finset S)
    (hS_orth : S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0)
    (hQp0 : ∀ β ∈ F, Q * β.val.p = 0)
    {P_F : C} (hPF_def : P_F = ∑ β ∈ F, β.val.p)
    (hPFp : IsStarProjection P_F) (hPF_le1 : (τ P_F).re ≤ 1)
    {B δ δ₀ : ℝ}
    (hS_err : ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ B)
    (hδ₀_le : δ₀ ≤ 1) (hδ₀_mul : (m : ℝ) * (3 * δ₀) ≤ δ)
    (hdiff_norm : ‖τ.toGNS (P - P_F)‖ ≤ δ₀) :
    ∑ j : Fin m, ‖τ.toGNS (Q * u j * P)‖ ^ 2 ≤ B + δ := by
  have hQuPF : ∑ j : Fin m, ‖τ.toGNS (Q * u j * P_F)‖ ^ 2 ≤ B := by
    rw [hPF_def]; exact (popaBlock_offDiag_QuPF_le hτ u hQp F hS_orth hQp0).trans hS_err
  calc ∑ j : Fin m, ‖τ.toGNS (Q * u j * P)‖ ^ 2
      ≤ ∑ j : Fin m, (‖τ.toGNS (Q * u j * P_F)‖ ^ 2 + 3 * δ₀) :=
        Finset.sum_le_sum fun j _ ↦
          popaBlock_offDiag_step_le u hu hQp hPFp hPF_le1 hδ₀_le hdiff_norm j
    _ = (∑ j : Fin m, ‖τ.toGNS (Q * u j * P_F)‖ ^ 2) + (m : ℝ) * (3 * δ₀) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ B + δ := by linarith

/-- Per-unitary $L^2$-error estimate when lifting a quantized block from an abstract corner `D`
along `ι : D →⋆ₙₐ[ℂ] C`. -/
lemma popaBlock_corner_err_le {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {τ : C →ₚ[ℂ] ℂ} {τ_N : D →ₚ[ℂ] ℂ}
    (ι : D →⋆ₙₐ[ℂ] C) {P Q : C} (hPp : IsStarProjection P) (hQp : IsStarProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hPQ1 : P + Q = 1)
    (hι_mul_Q : ∀ x : D, ι x * Q = ι x ∧ Q * ι x = ι x)
    {t : ℝ} (ht1 : t < 1)
    (hτ_N_re : ∀ x : D, (τ_N x).re = (1 - t)⁻¹ * (τ (ι x)).re)
    (hτ_N_norm : ∀ x : D, ‖τ_N.toGNS x‖ ^ 2 = (1 - t)⁻¹ * ‖τ.toGNS (ι x)‖ ^ 2)
    {u : C} {X v p_N b_N : D} (hp_N : IsStarProjection p_N)
    (hιX : ι X = Q * u * Q)
    (hι_defect : ι (1 - star X * X) = star (P * u * Q) * (P * u * Q))
    (hv_bound : ‖τ_N.toGNS ((v - X) * p_N)‖ ^ 2 ≤ (τ_N (p_N * (1 - star X * X) * p_N)).re) :
    ‖τ.toGNS (u * ι p_N - ι b_N)‖ ^ 2 ≤
      3 * (1 - t) * (τ_N (p_N * (1 - star X * X) * p_N)).re +
        2 * (1 - t) * ‖τ_N.toGNS (v * p_N - b_N)‖ ^ 2 := by
  let p : C := ι p_N
  have hp : IsStarProjection p :=
    ⟨by change ι p_N * ι p_N = ι p_N; rw [← nu_map_mul ι, hp_N.isIdempotentElem.eq],
     by change star (ι p_N) = ι p_N; rw [← nu_map_star ι, hp_N.isSelfAdjoint.star_eq]⟩
  have h1t_ne : (1 - t) ≠ 0 := by linarith
  have hpyth : ‖τ.toGNS (u * p - ι b_N)‖ ^ 2 =
      ‖τ.toGNS (P * (u * p - ι b_N))‖ ^ 2 + ‖τ.toGNS (Q * (u * p - ι b_N))‖ ^ 2 := by
    let pq : Fin 2 → C := fun i ↦ if i.val = 0 then P else Q
    have hsum2 := norm_toGNS_sum_sq_left τ (Finset.univ : Finset (Fin 2)) pq
      (fun i _ ↦ by fin_cases i <;> simp [pq, hPp, hQp])
      (fun i _ k _ hik ↦ by fin_cases i <;> fin_cases k <;> simp [pq, hPQ, hQP] at hik ⊢)
      (u * p - ι b_N)
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum2
    dsimp only [pq] at hsum2
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hsum2
    rw [hPQ1, one_mul] at hsum2
    exact hsum2
  have hPpart : P * (u * p - ι b_N) = P * u * p := by
    rw [mul_sub, ← (hι_mul_Q b_N).2, ← mul_assoc P Q, hPQ, zero_mul, sub_zero, mul_assoc]
  have hQpart : Q * (u * p - ι b_N) = ι ((X - v) * p_N) + ι (v * p_N - b_N) := by
    rw [mul_sub, (hι_mul_Q b_N).2, nu_map_mul ι, nu_map_sub ι, nu_map_sub ι, nu_map_mul ι, hιX]
    have h1 : Q * (u * p) = Q * u * Q * p := by
      calc Q * (u * p) = Q * (u * (Q * p)) := by change Q * (u * ι p_N) = _; rw [(hι_mul_Q p_N).2]
        _ = Q * u * Q * p := by simp only [mul_assoc]
    change Q * (u * p) - ι b_N = (Q * u * Q - ι v) * p + (ι v * p - ι b_N)
    rw [h1, sub_mul]; abel
  have hP_eq : ‖τ.toGNS (P * u * p)‖ ^ 2 =
      (1 - t) * (τ_N (p_N * (1 - star X * X) * p_N)).re := by
    rw [hτ_N_re, mul_inv_cancel_left₀ h1t_ne, nu_map_mul ι, nu_map_mul ι, hι_defect,
      norm_toGNS_sq_eq_re]
    congr 2
    have hpQ : p * Q = p := (hι_mul_Q p_N).1
    have hQp_eq : Q * p = p := (hι_mul_Q p_N).2
    rw [star_mul, star_mul, star_mul, star_mul, hPp.isSelfAdjoint.star_eq,
      hp.isSelfAdjoint.star_eq, hQp.isSelfAdjoint.star_eq]
    calc p * (star u * P) * (P * u * p)
        = (p * Q) * (star u * P) * (P * u * (Q * p)) := by rw [hpQ, hQp_eq]
      _ = p * (Q * (star u * P) * (P * u * Q)) * p := by simp only [mul_assoc]
  have hXv : ‖τ.toGNS (ι ((X - v) * p_N))‖ ^ 2 ≤
      (1 - t) * (τ_N (p_N * (1 - star X * X) * p_N)).re := by
    have h2 : ι ((X - v) * p_N) = -ι ((v - X) * p_N) := by
      rw [← nu_map_neg ι, ← neg_mul, neg_sub]
    rw [h2, map_neg, norm_neg]
    have hneg : ‖τ.toGNS (ι ((v - X) * p_N))‖ ^ 2 =
        (1 - t) * ‖τ_N.toGNS ((v - X) * p_N)‖ ^ 2 := by
      rw [hτ_N_norm, mul_inv_cancel_left₀ h1t_ne]
    rw [hneg]
    exact mul_le_mul_of_nonneg_left hv_bound (by linarith)
  have hvb : ‖τ.toGNS (ι (v * p_N - b_N))‖ ^ 2 = (1 - t) * ‖τ_N.toGNS (v * p_N - b_N)‖ ^ 2 := by
    rw [hτ_N_norm, mul_inv_cancel_left₀ h1t_ne]
  have hQle : ‖τ.toGNS (Q * (u * p - ι b_N))‖ ^ 2 ≤
      2 * ‖τ.toGNS (ι ((X - v) * p_N))‖ ^ 2 + 2 * ‖τ.toGNS (ι (v * p_N - b_N))‖ ^ 2 := by
    rw [hQpart, map_add τ.toGNS]
    exact norm_add_sq_le_two_mul _ _
  rw [hpyth, hPpart, hP_eq]
  linarith

/-- Lifting a quantized matrix block from an abstract corner algebra `D` into `C` along `ι`,
preserving Popa's barrier increment inequality. -/
lemma popaBlock_lift_from_corner {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    {τ : C →ₚ[ℂ] ℂ} {τ_N : D →ₚ[ℂ] ℂ} (ι : D →⋆ₙₐ[ℂ] C)
    {P Q : C} (hPp : IsStarProjection P) (hQp : IsStarProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hPQ1 : P + Q = 1)
    (hι_mul_Q : ∀ x : D, ι x * Q = ι x ∧ Q * ι x = ι x)
    {m : ℕ} (u : Fin m → C) (X v : Fin m → D)
    (hιX : ∀ j, ι (X j) = Q * u j * Q)
    (hι_defect : ∀ j, ι (1 - star (X j) * X j) = star (P * u j * Q) * (P * u j * Q))
    (hv_bound : ∀ j p, IsStarProjection p →
      ‖τ_N.toGNS ((v j - X j) * p)‖ ^ 2 ≤ (τ_N (p * (1 - star (X j) * X j) * p)).re)
    {α γ t : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ht_nn : 0 ≤ t) (ht_lt : t < 1 - γ)
    (hτ_N_re : ∀ x : D, (τ_N x).re = (1 - t)⁻¹ * (τ (ι x)).re)
    (hτ_N_norm : ∀ x : D, ‖τ_N.toGNS x‖ ^ 2 = (1 - t)⁻¹ * ‖τ.toGNS (ι x)‖ ^ 2)
    {h_N : D} (hh_N_def : h_N = ∑ j : Fin m, (1 - star (X j) * X j))
    (hh_N_tr : (τ_N h_N).re ≤ popaBarrier α t / (1 - t))
    {p_N : D} {k : ℕ} {e_N : Fin k → Fin k → D} {b_N : Fin m → D}
    (hp_N : IsStarProjection p_N) (hp_N_pos : 0 < (τ_N p_N).re)
    (hp_N_le : (τ_N p_N).re ≤ (1 - γ - t) / (1 - t)) (hk_pos : 0 < k)
    (he_N_star : ∀ r s, star (e_N r s) = e_N s r)
    (he_N_mul : ∀ r s t w, e_N r s * e_N t w = if s = t then e_N r w else 0)
    (he_N_sum : ∑ r : Fin k, e_N r r = p_N)
    (hb_N_span : ∀ j, ∃ c : Fin k → Fin k → ℂ, b_N j = ∑ r, ∑ s, c r s • e_N r s)
    (hb_N_err : ∑ j : Fin m, ‖τ_N.toGNS (v j * p_N - b_N j)‖ ^ 2 ≤ (α / 4) * (τ_N p_N).re)
    (hh_N_bound : (τ_N (p_N * h_N * p_N)).re ≤ ((τ_N h_N).re + α / 6) * (τ_N p_N).re) :
    ∃ β₀ : PopaBlock C m,
      0 < (τ β₀.p).re ∧
      P * β₀.p = 0 ∧ β₀.p * P = 0 ∧
      t + (τ β₀.p).re ≤ 1 - γ ∧
      ∑ j : Fin m, ‖τ.toGNS (u j * β₀.p - β₀.b j)‖ ^ 2 ≤
        popaBarrier α (t + (τ β₀.p).re) - popaBarrier α t := by
  let p : C := ι p_N
  have hp : IsStarProjection p :=
    ⟨by change ι p_N * ι p_N = ι p_N; rw [← nu_map_mul ι, hp_N.isIdempotentElem.eq],
     by change star (ι p_N) = ι p_N; rw [← nu_map_star ι, hp_N.isSelfAdjoint.star_eq]⟩
  have hp_τ : (τ p).re = (1 - t) * (τ_N p_N).re := by
    rw [hτ_N_re p_N, mul_inv_cancel_left₀ (by linarith : (1 - t) ≠ 0)]
  have hp_pos : 0 < (τ p).re := hp_τ ▸ mul_pos (by linarith) hp_N_pos
  have hts_le : t + (τ p).re ≤ 1 - γ := by
    rw [hp_τ]
    have h1 := mul_le_mul_of_nonneg_left hp_N_le (show 0 ≤ 1 - t by linarith)
    rw [mul_div_cancel₀ _ (by linarith : (1 - t) ≠ 0)] at h1
    linarith
  have hPp0 : P * p = 0 := by
    change P * ι p_N = 0; rw [← (hι_mul_Q p_N).2, ← mul_assoc, hPQ, zero_mul]
  have hpP0 : p * P = 0 := by
    change ι p_N * P = 0; rw [← (hι_mul_Q p_N).1, mul_assoc, hQP, mul_zero]
  let β₀ : PopaBlock C m :=
    { p := p
      k := k
      e := fun r s ↦ ι (e_N r s)
      b := fun j ↦ ι (b_N j)
      hp := hp
      hk := hk_pos
      he_star := fun r s ↦ by rw [← nu_map_star ι, he_N_star]
      he_mul := fun r s r' s' ↦ by
        rw [← nu_map_mul ι, he_N_mul]; split_ifs
        · rfl
        · exact nu_map_zero ι
      he_sum := by rw [← nu_map_sum ι, he_N_sum]
      hb_span := fun j ↦ by
        obtain ⟨c, hc⟩ := hb_N_span j
        refine ⟨c, ?_⟩
        rw [hc, nu_map_sum ι]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [nu_map_sum ι]
        exact Finset.sum_congr rfl fun s _ ↦ nu_map_smul ι _ _ }
  refine ⟨β₀, hp_pos, hPp0, hpP0, hts_le, ?_⟩
  have hsum_hN : ∑ j : Fin m, (τ_N (p_N * (1 - star (X j) * X j) * p_N)).re =
      (τ_N (p_N * h_N * p_N)).re := by
    rw [hh_N_def, Finset.mul_sum, Finset.sum_mul, map_sum, Complex.re_sum]
  calc ∑ j : Fin m, ‖τ.toGNS (u j * β₀.p - β₀.b j)‖ ^ 2
      ≤ ∑ j : Fin m, (3 * (1 - t) * (τ_N (p_N * (1 - star (X j) * X j) * p_N)).re +
          2 * (1 - t) * ‖τ_N.toGNS (v j * p_N - b_N j)‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦
          popaBlock_corner_err_le ι hPp hQp hPQ hQP hPQ1 hι_mul_Q (by linarith) hτ_N_re hτ_N_norm
            hp_N (hιX j) (hι_defect j) (hv_bound j p_N hp_N)
    _ = 3 * (1 - t) * (τ_N (p_N * h_N * p_N)).re +
          2 * (1 - t) * ∑ j : Fin m, ‖τ_N.toGNS (v j * p_N - b_N j)‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_hN]
    _ ≤ 3 * (1 - t) * (((τ_N h_N).re + α / 6) * (τ_N p_N).re) +
          2 * (1 - t) * ((α / 4) * (τ_N p_N).re) := by
        have h1 := mul_le_mul_of_nonneg_left hh_N_bound (show 0 ≤ 3 * (1 - t) by linarith)
        have h2 := mul_le_mul_of_nonneg_left hb_N_err (show 0 ≤ 2 * (1 - t) by linarith)
        linarith
    _ = (3 * (τ_N h_N).re + α) * (τ β₀.p).re := by
        change _ = (3 * (τ_N h_N).re + α) * (τ p).re
        rw [hp_τ]; ring
    _ ≤ (3 * popaBarrier α t / (1 - t) + α) * (τ β₀.p).re := by
        have h1 : 3 * (τ_N h_N).re + α ≤ 3 * popaBarrier α t / (1 - t) + α := by
          have : 3 * popaBarrier α t / (1 - t) = 3 * (popaBarrier α t / (1 - t)) := by ring
          linarith
        exact mul_le_mul_of_nonneg_right h1 hp_pos.le
    _ ≤ popaBarrier α (t + (τ β₀.p).re) - popaBarrier α t :=
        popaBarrier_step hα ht_nn hp_pos (by linarith)

/-- Total $L^2$-approximation error for the direct sum of finitely many pairwise orthogonal
quantized blocks `F₀` with trace defect `q₀ = 1 - ∑ β ∈ F₀, β.p`. -/
lemma popaBlock_finset_approx_err_lt {τ : C →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {m : ℕ} (u : Fin m → C) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {S : Set (PopaBlock C m)} (F₀ : Finset S)
    (hS_orth : S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0)
    {α γ ε : ℝ} (hγ_pos : 0 < γ) (hα_def : α = (ε / 2) * γ ^ 4)
    (hγ_eps : 2 * (m : ℝ) * γ ≤ ε / 2) (hε : 0 < ε)
    (hF₀_gt : 1 - 2 * γ < ∑ β ∈ F₀, (τ β.val.p).re)
    (hF₀_err : ∑ β ∈ F₀, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤
      popaBarrier α (1 - γ)) :
    ∑ j : Fin m, ‖τ.toGNS (u j - ∑ β ∈ F₀, β.val.b j)‖ ^ 2 < ε := by
  let P₀ : C := ∑ β ∈ F₀, β.val.p
  have hP₀p : IsStarProjection P₀ := by
    refine ⟨?_, ?_⟩
    · change (∑ β ∈ F₀, β.val.p) * (∑ β ∈ F₀, β.val.p) = ∑ β ∈ F₀, β.val.p
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun β₁ h₁ ↦ ?_
      rw [Finset.sum_eq_single β₁
        (fun β₂ _ hne ↦ hS_orth β₁.property β₂.property (Subtype.coe_ne_coe.mpr hne.symm))
        (fun h ↦ (h h₁).elim), β₁.val.hp.isIdempotentElem.eq]
    · change star (∑ β ∈ F₀, β.val.p) = ∑ β ∈ F₀, β.val.p
      rw [star_sum]
      exact Finset.sum_congr rfl fun β _ ↦ β.val.hp.isSelfAdjoint.star_eq
  let q₀ : C := 1 - P₀
  have hq₀p : IsStarProjection q₀ := hP₀p.one_sub
  have hq₀_τ : (τ q₀).re < 2 * γ := by
    dsimp only [q₀, P₀]
    rw [map_sub, hτ.map_one, map_sum, Complex.sub_re, Complex.one_re, Complex.re_sum]
    linarith
  have hβq : ∀ β ∈ F₀, β.val.p * q₀ = 0 := fun β hβ ↦ by
    have hmul : β.val.p * P₀ = β.val.p := by
      dsimp only [P₀]
      rw [Finset.mul_sum, Finset.sum_eq_single β
        (fun b _ hne ↦ hS_orth β.property b.property (Subtype.coe_ne_coe.mpr hne.symm))
        (fun h ↦ (h hβ).elim), β.val.hp.isIdempotentElem.eq]
    dsimp only [q₀]; rw [mul_sub, mul_one, hmul, sub_self]
  have hterm_j : ∀ j : Fin m,
      ‖τ.toGNS (u j - ∑ β ∈ F₀, β.val.b j)‖ ^ 2 =
        (∑ β ∈ F₀, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2) + (τ q₀).re := fun j ↦ by
    let idx := Option F₀
    let q_opt : idx → C := Option.elim' q₀ (fun β : F₀ ↦ β.val.val.p)
    have hq_opt_p : ∀ x : idx, IsStarProjection (q_opt x) := fun x ↦ by
      cases x with | none => exact hq₀p | some β => exact β.val.val.hp
    have hq_opt_o : ∀ x y : idx, x ≠ y → q_opt x * q_opt y = 0 := by
      rintro (_ | ⟨β₁, h1⟩) (_ | ⟨β₂, h2⟩) hne
      · exact absurd rfl hne
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection β₂.val.hp hq₀p (hβq β₂ h2)
      · exact hβq β₁ h1
      · exact hS_orth β₁.property β₂.property (fun h ↦ hne (congrArg some (Subtype.ext
          (Subtype.ext h))))
    have hq_opt_sum : ∑ x : idx, q_opt x = 1 := by
      rw [Fintype.sum_option]
      dsimp only [q_opt, Option.elim']
      rw [Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.p)]
      dsimp only [q₀, P₀]; abel
    have hsum_sq := norm_toGNS_sum_sq_right hτ Finset.univ q_opt (fun x _ ↦ hq_opt_p x)
      (fun x _ y _ hxy ↦ hq_opt_o x y hxy) (u j - ∑ β ∈ F₀, β.val.b j)
    rw [hq_opt_sum, mul_one, Fintype.sum_option] at hsum_sq
    rw [hsum_sq]
    dsimp only [q_opt, Option.elim']
    rw [add_comm]
    have hnone : ‖τ.toGNS ((u j - ∑ β ∈ F₀, β.val.b j) * q₀)‖ ^ 2 = (τ q₀).re := by
      have hBq0 : (∑ β ∈ F₀, β.val.b j) * q₀ = 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun β hβ ↦ ?_
        rw [← β.val.b_mul_p j, mul_assoc, hβq β hβ, mul_zero]
      rw [sub_mul, hBq0, sub_zero, norm_toGNS_sq_eq_re, star_mul, hq₀p.isSelfAdjoint.star_eq,
        mul_assoc, ← mul_assoc (star (u j)), (hu j).1, one_mul, hq₀p.isIdempotentElem.eq]
    have hsome : ∑ β : F₀, ‖τ.toGNS ((u j - ∑ β' ∈ F₀, β'.val.b j) * β.val.val.p)‖ ^ 2 =
        ∑ β ∈ F₀, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 := by
      rw [← Finset.sum_coe_sort F₀ (fun β : S ↦ ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2)]
      refine Finset.sum_congr rfl fun ⟨β, hβ⟩ _ ↦ ?_
      have hsum_b : (∑ β' ∈ F₀, β'.val.b j) * β.val.p = β.val.b j := by
        rw [Finset.sum_mul, Finset.sum_eq_single β]
        · exact β.val.b_mul_p j
        · intro β' _ hne
          rw [← β'.val.b_mul_p j, mul_assoc,
            hS_orth β'.property β.property (Subtype.coe_ne_coe.mpr hne), mul_zero]
        · intro h; exact absurd hβ h
      rw [sub_mul, hsum_b]
    rw [hnone, hsome]
  have hbar_lt : popaBarrier α (1 - γ) < ε / 2 := by
    rw [popaBarrier, hα_def]
    have h1 : (1 - (1 - γ))⁻¹ ^ 4 = γ⁻¹ ^ 4 := by congr 2; ring
    rw [h1]
    have h2 : γ ^ 4 * γ⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hγ_pos.ne', one_pow]
    have h3 : (ε / 2) * γ ^ 4 * (γ⁻¹ ^ 4 - 1) = ε / 2 - (ε / 2) * γ ^ 4 := by
      linear_combination (ε / 2) * h2
    nlinarith [pow_pos hγ_pos 4]
  calc ∑ j : Fin m, ‖τ.toGNS (u j - ∑ β ∈ F₀, β.val.b j)‖ ^ 2
      = ∑ j : Fin m, ((∑ β ∈ F₀, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2) + (τ q₀).re) :=
        Finset.sum_congr rfl fun j _ ↦ hterm_j j
    _ = (∑ β ∈ F₀, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2) +
          (m : ℝ) * (τ q₀).re := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ popaBarrier α (1 - γ) + (m : ℝ) * (τ q₀).re := by linarith
    _ < ε / 2 + 2 * (m : ℝ) * γ := by
        have hm : (m : ℝ) * (τ q₀).re ≤ (m : ℝ) * (2 * γ) :=
          mul_le_mul_of_nonneg_left hq₀_τ.le (Nat.cast_nonneg m)
        linarith
    _ ≤ ε := by linarith

end AbstractCStar

end VonNeumannAlgebra
