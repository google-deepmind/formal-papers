module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Complement.Gaschutz

/-!
# Cohomological Transfer Vanishing and Gaschütz's Conjugacy and Sylow Theorems

Let `G` be a group acting by automorphisms on an abelian group `M`, and let `N` be an abelian
normal subgroup of `G` acted upon by ambient conjugation (`Subgroup.conjugationAction`). This
module establishes the cohomological transfer descent for multiplicative `1`-coboundaries across
a subgroup of coprime index, builds the crossed-projection ratio dictionary relating conjugacy of
subgroup complements to `1`-coboundaries, and deduces Gaschütz's complement conjugacy theorem,
Zassenhaus's conjugacy theorem for abelian normal Hall subgroups, and Gaschütz's Sylow
local-to-global complementation criteria.

## Main declarations

* `PaperLib.groupCohomology.isMulCoboundary₁_iff`,
  `PaperLib.groupCohomology.IsMulCoboundary₁.isMulCocycle₁`,
  `PaperLib.groupCohomology.isMulCoboundary₁_one`,
  `PaperLib.groupCohomology.IsMulCoboundary₁.mul`,
  `PaperLib.groupCohomology.IsMulCoboundary₁.inv`,
  `PaperLib.groupCohomology.IsMulCoboundary₁.div`,
  `PaperLib.groupCohomology.IsMulCoboundary₁.pow`: algebraic closure API for multiplicative
  `1`-coboundaries.
* `PaperLib.groupCohomology.isMulCoboundary₁_iff_restrict_of_coprime_index`: a multiplicative
  `1`-cocycle `c : G → M` is a `1`-coboundary on `G` if and only if its restriction to `H ≤ G` is
  a `1`-coboundary on `H`, whenever `Nat.Coprime H.index (Nat.card M)` (with no finiteness
  assumption on `G` or `M`).
* `PaperLib.Subgroup.IsComplement'.conjAct_smul`: any conjugate of a complement of a normal
  subgroup `N` is again a complement of `N`.
* `PaperLib.Subgroup.IsComplement'.exists_conjAct_smul_eq_iff_exists_mem`: two complements of `N`
  are conjugate in `G` if and only if they are conjugate by an element of `N`.
* `PaperLib.Subgroup.IsComplement'.crossedProjectionRatio`,
  `PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_def`,
  `PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_apply`,
  `PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_coe_eq_one`,
  `PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_self`,
  `PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_symm`,
  `PaperLib.Subgroup.IsComplement'.crossedProjectionRatio_trans`,
  `PaperLib.Subgroup.IsComplement'.isMulCocycle₁_crossedProjectionRatio`: the crossed-projection
  ratio `g ↦ h₂.crossedProjection g / h₁.crossedProjection g : G → N` of two complements of `N`.
* `PaperLib.Subgroup.IsComplement'.crossedProjection_conjAct_coe`,
  `PaperLib.Subgroup.IsComplement'.conjAct_coe_smul_eq_iff_crossedProjectionRatio`,
  `PaperLib.Subgroup.IsComplement'.exists_conjAct_smul_eq_iff_isMulCoboundary₁`: dictionary between
  conjugation of complements by `a ∈ N` and the `1`-coboundary equation for
  `crossedProjectionRatio`.
* `PaperLib.Subgroup.IsComplement'.conjAct_coe_smul_eq_iff_inv_mul_mem_center`,
  `PaperLib.Subgroup.IsComplement'.existsUnique_mem_conjAct_smul_eq_of_inf_center_eq_bot`:
  stabilizer and uniqueness criteria for the conjugating element in `N` modulo
  `N ⊓ Subgroup.center G`.
* `PaperLib.Subgroup.IsComplement'.exists_mem_conjAct_smul_eq_iff_inf_of_coprime_index`,
  `PaperLib.Subgroup.IsComplement'.exists_conjAct_smul_eq_iff_inf_of_coprime_index`,
  `PaperLib.Subgroup.IsComplement'.exists_mem_conjAct_smul_eq_of_forall_isLocalComplement`:
  Gaschütz's complement conjugacy theorem across a subgroup `H ≥ N` of index coprime to
  `Nat.card N`.
* `PaperLib.Subgroup.IsComplement'.exists_mem_conjAct_smul_eq_of_coprime`: Zassenhaus's conjugacy
  theorem for complements of an abelian normal subgroup of index coprime to its order.
* `PaperLib.Subgroup.exists_isComplement'_iff_isLocalComplement_sylow_of_isPGroup`,
  `PaperLib.Subgroup.exists_isComplement'_sylow_tfae`,
  `PaperLib.Subgroup.exists_isComplement'_iff_forall_sylow_isLocalComplement`: Gaschütz's Sylow
  local-to-global complementation theorems for finite groups.
* `PaperLib.Subgroup.existsUnique_alternatingGroup_fin_three_conjAct_smul_eq`,
  `PaperLib.Subgroup.exists_kleinFour_isComplement'_not_conjAct_smul_eq`: concrete `[Nontrivial]`
  positive and negative witnesses on `Equiv.Perm (Fin 3)` and `Multiplicative (ZMod 2 × ZMod 2)`.
-/

public section

open scoped Pointwise IsMulCommutative

/-! ### Multiplicative `1`-coboundaries and coprime-index descent -/

namespace PaperLib.groupCohomology

open _root_.groupCohomology

section SMul

variable {G M : Type*} [CommGroup M] [SMul G M]

/-- Explicit existential characterization of a multiplicative `1`-coboundary `f : G → M`. -/
theorem isMulCoboundary₁_iff {f : G → M} :
    IsMulCoboundary₁ f ↔ ∃ x : M, ∀ g : G, g • x / x = f g :=
  Iff.rfl

end SMul

section Monoid

variable {G M : Type*} [Monoid G] [CommGroup M] [MulDistribMulAction G M]

/-- Every multiplicative `1`-coboundary for a distributive monoid action on an abelian group is a
multiplicative `1`-cocycle. -/
theorem IsMulCoboundary₁.isMulCocycle₁ {f : G → M} (hf : IsMulCoboundary₁ f) :
    IsMulCocycle₁ f := by
  obtain ⟨x, hx⟩ := hf
  intro g h
  rw [← hx (g * h), ← hx h, ← hx g, mul_smul, smul_div', div_mul_div_cancel]

/-- The constant map `1 : G → M` is a multiplicative `1`-coboundary. -/
@[simp]
theorem isMulCoboundary₁_one : IsMulCoboundary₁ (1 : G → M) :=
  ⟨1, fun g ↦ by simp⟩

/-- Pointwise products of multiplicative `1`-coboundaries are multiplicative `1`-coboundaries. -/
theorem IsMulCoboundary₁.mul {f₁ f₂ : G → M} (hf₁ : IsMulCoboundary₁ f₁)
    (hf₂ : IsMulCoboundary₁ f₂) : IsMulCoboundary₁ (f₁ * f₂) := by
  obtain ⟨x₁, hx₁⟩ := hf₁
  obtain ⟨x₂, hx₂⟩ := hf₂
  exact ⟨x₁ * x₂, fun g ↦ by rw [Pi.mul_apply, ← hx₁ g, ← hx₂ g, smul_mul', div_mul_div_comm]⟩

/-- Pointwise inverses of multiplicative `1`-coboundaries are multiplicative `1`-coboundaries. -/
theorem IsMulCoboundary₁.inv {f : G → M} (hf : IsMulCoboundary₁ f) :
    IsMulCoboundary₁ f⁻¹ := by
  obtain ⟨x, hx⟩ := hf
  exact ⟨x⁻¹, fun g ↦ by rw [Pi.inv_apply, ← hx g, smul_inv', inv_div_inv, inv_div]⟩

/-- Pointwise ratios of multiplicative `1`-coboundaries are multiplicative `1`-coboundaries. -/
theorem IsMulCoboundary₁.div {f₁ f₂ : G → M} (hf₁ : IsMulCoboundary₁ f₁)
    (hf₂ : IsMulCoboundary₁ f₂) : IsMulCoboundary₁ (f₁ / f₂) :=
  div_eq_mul_inv f₁ f₂ ▸ IsMulCoboundary₁.mul hf₁ (IsMulCoboundary₁.inv hf₂)

/-- Pointwise natural powers of multiplicative `1`-coboundaries are multiplicative
`1`-coboundaries. -/
theorem IsMulCoboundary₁.pow {f : G → M} (hf : IsMulCoboundary₁ f) (n : ℕ) :
    IsMulCoboundary₁ (f ^ n) := by
  obtain ⟨x, hx⟩ := hf
  exact ⟨x ^ n, fun g ↦ by rw [Pi.pow_apply, ← hx g, smul_pow', div_pow]⟩

end Monoid

section Group

variable {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]

/-- **Coboundary descent across coprime index.** Let `G` act on a commutative group `M` by group
automorphisms, let `H ≤ G` satisfy `Nat.Coprime H.index (Nat.card M)`, and let `c : G → M` be a
multiplicative `1`-cocycle. Then `c` is a `1`-coboundary on `G` if and only if its restriction to
`H` is a `1`-coboundary on `H`.

No finiteness of `G` or `M` is assumed: when `H.index = 0`, coprimality forces `M` to be
subsingleton; when `Nat.card M = 0`, coprimality forces `H.index = 1`. -/
theorem isMulCoboundary₁_iff_restrict_of_coprime_index (H : Subgroup G)
    (hcop : Nat.Coprime H.index (Nat.card M)) {c : G → M} (hc : IsMulCocycle₁ c) :
    IsMulCoboundary₁ c ↔ IsMulCoboundary₁ (fun x : H ↦ c x) := by
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun x ↦ ha x⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  rcases eq_or_ne H.index 0 with hH | hH
  · rw [hH, Nat.coprime_zero_left] at hcop
    have : Subsingleton M := (Nat.card_eq_one_iff_unique.mp hcop).1
    exact ⟨1, fun _ ↦ Subsingleton.elim _ _⟩
  have : H.FiniteIndex := ⟨hH⟩
  let _ := H.fintypeQuotientOfFiniteIndex
  let t : G ⧸ H → G := Quotient.out
  have ht : ∀ u : G ⧸ H, (QuotientGroup.mk (t u) : G ⧸ H) = u := Quotient.out_eq'
  let β : G → M := fun g ↦ g • b / b
  have hβ : IsMulCocycle₁ β := IsMulCoboundary₁.isMulCocycle₁ ⟨b, fun _ ↦ rfl⟩
  have hres : (fun x : H ↦ c x) = fun x : H ↦ β x := funext fun x ↦ (hb x).symm
  let uc : M := ∏ u : G ⧸ H, c (t u)
  let uβ : M := ∏ u : G ⧸ H, β (t u)
  let w : M := b ^ H.index * uβ / uc
  have hw (g : G) : g • w / w = c g ^ H.index := by
    have htr := congrArg (fun f : H → M ↦ TauCeti.crossedTransfer H t ht f g) hres
    rw [TauCeti.crossedTransfer_restrict H t ht hc g,
      TauCeti.crossedTransfer_restrict H t ht hβ g] at htr
    have hβpow : β g ^ H.index = g • b ^ H.index / b ^ H.index := by
      simp only [β, div_pow, smul_pow']
    rw [hβpow, div_mul_div_comm, ← smul_mul'] at htr
    symm
    simpa only [w, uc, uβ, smul_div', div_div_div_comm] using eq_div_of_mul_eq' htr
  refine ⟨w ^ ((H.index : ZMod (Nat.card M))⁻¹).val, fun g ↦ ?_⟩
  rw [smul_pow', ← div_pow, hw g, pow_pow_zmod_val_inv hcop.symm]

end Group

end PaperLib.groupCohomology

/-! ### Crossed-projection ratio and complement conjugacy dictionary -/

namespace PaperLib.Subgroup

open _root_.Subgroup _root_.groupCohomology PaperLib.groupCohomology

private lemma map_conj_eq_conjAct_smul {G : Type*} [Group G] (g : G) (D : Subgroup G) :
    D.map (MulAut.conj g : G →* G) = ConjAct.toConjAct g • D := by
  ext x
  rw [← MulEquiv.toMonoidHom_eq_coe, mem_map_equiv, mem_conjAct_smul_iff, MulAut.conj_symm_apply]

namespace IsComplement'

section General

variable {G : Type*} [Group G] {N D D₁ D₂ D₃ : Subgroup G}

/-- Any ambient conjugate `g D g⁻¹` of a complement `D` of a normal subgroup `N` is again a
complement of `N`. Commutativity of `N` is not required. -/
theorem conjAct_smul [N.Normal] (h : N.IsComplement' D) (g : G) :
    N.IsComplement' (ConjAct.toConjAct g • D) := by
  have hm := (isLocalComplement_top_iff.mpr h).map
    (f := (MulAut.conj g : G →* G)) (MulAut.conj g).injective
  apply isLocalComplement_top_iff.mp
  rwa [Normal.map_conj_eq N g,
    map_top_of_surjective (MulAut.conj g : G →* G) (MulAut.conj g).surjective,
    map_conj_eq_conjAct_smul] at hm

/-- If `D₁` complements `N` in `G`, then `D₁` and `D₂` are conjugate in `G` if and only if they
are conjugate by an element of `N`. Neither normality nor commutativity of `N` is needed. -/
theorem exists_conjAct_smul_eq_iff_exists_mem (h₁ : N.IsComplement' D₁) :
    (∃ g : G, ConjAct.toConjAct g • D₁ = D₂) ↔
      ∃ a : N, ConjAct.toConjAct (a : G) • D₁ = D₂ := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨a, ha⟩⟩
  obtain ⟨⟨a, d₁⟩, rfl⟩ : ∃ p : N × D₁, (p.1 : G) * p.2 = g :=
    ⟨h₁.equiv g, h₁.equiv_fst_mul_equiv_snd g⟩
  exact ⟨a,
    (conjAct_smul_mul_right_of_mem_normalizer D₁ a (le_normalizer d₁.property)).symm.trans hg⟩

/-- The **crossed-projection ratio** `g ↦ h₂.crossedProjection g / h₁.crossedProjection g` of two
complements `D₁` and `D₂` of `N` in `G`. -/
noncomputable def crossedProjectionRatio (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂)
    (g : G) : N :=
  h₂.crossedProjection g / h₁.crossedProjection g

/-- Function-level unfolding equation for
`PaperLib.Subgroup.IsComplement'.crossedProjectionRatio`. -/
theorem crossedProjectionRatio_def (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂) :
    crossedProjectionRatio h₁ h₂ = fun g ↦ h₂.crossedProjection g / h₁.crossedProjection g :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.Subgroup.IsComplement'.crossedProjectionRatio`. -/
@[simp, grind =]
theorem crossedProjectionRatio_apply (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂) (g : G) :
    crossedProjectionRatio h₁ h₂ g = h₂.crossedProjection g / h₁.crossedProjection g :=
  (rfl)

/-- The crossed-projection ratio of two complements of `N` is identically `1` on `N`. -/
theorem crossedProjectionRatio_coe_eq_one (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂)
    (n : N) : crossedProjectionRatio h₁ h₂ n = 1 := by
  simp

/-- The crossed-projection ratio of a complement with itself is identically `1`. -/
@[simp, grind =]
theorem crossedProjectionRatio_self (h : N.IsComplement' D) :
    crossedProjectionRatio h h = 1 := by
  ext g
  simp

/-- Swapping the two complements inverts their crossed-projection ratio pointwise. -/
theorem crossedProjectionRatio_symm (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂)
    (g : G) : crossedProjectionRatio h₂ h₁ g = (crossedProjectionRatio h₁ h₂ g)⁻¹ := by
  simp [inv_div]

/-- Transitivity (chain rule) for crossed-projection ratios across three complements of `N`. -/
theorem crossedProjectionRatio_trans (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂)
    (h₃ : N.IsComplement' D₃) (g : G) :
    crossedProjectionRatio h₂ h₃ g * crossedProjectionRatio h₁ h₂ g =
      crossedProjectionRatio h₁ h₃ g := by
  simp [div_mul_div_cancel]

private lemma eq_iff_crossedProjection_eq (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂) :
    D₁ = D₂ ↔ ∀ g : G, h₁.crossedProjection g = h₂.crossedProjection g := by
  refine ⟨by rintro rfl; exact fun _ ↦ rfl, fun h ↦ ?_⟩
  ext g
  rw [← h₁.crossedProjection_eq_one_iff, ← h₂.crossedProjection_eq_one_iff, h g]

private lemma inf_eq_inf_iff_crossedProjection_eq {H : Subgroup G} (h₁ : N.IsComplement' D₁)
    (h₂ : N.IsComplement' D₂) (hNH : N ≤ H) :
    D₁ ⊓ H = D₂ ⊓ H ↔ ∀ x : H, h₁.crossedProjection x = h₂.crossedProjection x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨⟨n, d₁⟩, hx⟩ : ∃ p : N × D₁, (p.1 : G) * p.2 = x :=
      ⟨h₁.equiv x, h₁.equiv_fst_mul_equiv_snd x⟩
    have hdH : (d₁ : G) ∈ H := by
      rw [eq_inv_mul_of_mul_eq hx]
      exact H.mul_mem (H.inv_mem (hNH n.property)) x.property
    have hd₂ : (d₁ : G) ∈ D₂ :=
      (h ▸ (show (d₁ : G) ∈ D₁ ⊓ H from mem_inf.mpr ⟨d₁.property, hdH⟩)).1
    rw [← hx, h₁.crossedProjection_mul, h₂.crossedProjection_mul n ⟨d₁, hd₂⟩]
  · ext g
    simp only [mem_inf]
    exact and_congr_left fun hgH ↦ by
      rw [← h₁.crossedProjection_eq_one_iff, ← h₂.crossedProjection_eq_one_iff, h ⟨g, hgH⟩]

end General

section Abelian

variable {G : Type*} [Group G] {N H D₁ D₂ : Subgroup G} [N.Normal] [IsMulCommutative N]

attribute [local instance] conjugationAction

/-- For an abelian normal subgroup `N`, the crossed-projection ratio of two complements is a
multiplicative `1`-cocycle for the conjugation action of `G` on `N`. -/
theorem isMulCocycle₁_crossedProjectionRatio (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂) :
    IsMulCocycle₁ (crossedProjectionRatio h₁ h₂) := by
  intro g k
  rw [crossedProjectionRatio_apply, crossedProjectionRatio_apply, crossedProjectionRatio_apply,
    h₂.isMulCocycle₁_crossedProjection, h₁.isMulCocycle₁_crossedProjection, smul_div',
    div_mul_div_comm]

/-- Conjugating a complement `D₁` of an abelian normal subgroup `N` by `a ∈ N` multiplies its
crossed projection by the principal `1`-coboundary `g ↦ g • a / a`. -/
theorem crossedProjection_conjAct_coe (h₁ : N.IsComplement' D₁) (a : N) (g : G) :
    (conjAct_smul h₁ (a : G)).crossedProjection g = h₁.crossedProjection g * (g • a / a) := by
  obtain ⟨⟨n, d₁⟩, rfl⟩ : ∃ p : N × D₁, (p.1 : G) * p.2 = g :=
    ⟨h₁.equiv g, h₁.equiv_fst_mul_equiv_snd g⟩
  have hna : ((n : G) * d₁) • a = (d₁ : G) • a := by rw [mul_smul, conjugationAction_coe_smul]
  let m : N := n * (((n : G) * d₁) • a / a)
  have hd' : (a : G) * d₁ * (a : G)⁻¹ ∈ ConjAct.toConjAct (a : G) • D₁ := by
    rw [mem_conjAct_smul_iff]; simp [mul_assoc]
  have hprod : (m : G) * ((a : G) * d₁ * (a : G)⁻¹) = (n : G) * d₁ := by
    simp only [m, hna, _root_.Subgroup.coe_mul, div_eq_mul_inv, InvMemClass.coe_inv,
      coe_conjugationAction_smul]
    group
  rw [← hprod, (conjAct_smul h₁ (a : G)).crossedProjection_mul m ⟨_, hd'⟩,
    hprod, h₁.crossedProjection_mul]

/-- An element `a ∈ N` conjugates `D₁` onto `D₂` if and only if the principal crossed homomorphism
`g ↦ g • a / a` equals the crossed-projection ratio `crossedProjectionRatio h₁ h₂`. -/
theorem conjAct_coe_smul_eq_iff_crossedProjectionRatio (h₁ : N.IsComplement' D₁)
    (h₂ : N.IsComplement' D₂) (a : N) :
    ConjAct.toConjAct (a : G) • D₁ = D₂ ↔
      ∀ g : G, g • a / a = crossedProjectionRatio h₁ h₂ g := by
  rw [eq_iff_crossedProjection_eq (conjAct_smul h₁ (a : G)) h₂]
  refine forall_congr' fun g ↦ ?_
  rw [crossedProjection_conjAct_coe h₁ a g, crossedProjectionRatio_apply, mul_comm,
    eq_div_iff_mul_eq']

/-- Two complements `D₁` and `D₂` of an abelian normal subgroup `N` are conjugate in `G` if and
only if their crossed-projection ratio is a multiplicative `1`-coboundary on `G`. -/
theorem exists_conjAct_smul_eq_iff_isMulCoboundary₁ (h₁ : N.IsComplement' D₁)
    (h₂ : N.IsComplement' D₂) :
    (∃ g : G, ConjAct.toConjAct g • D₁ = D₂) ↔
      IsMulCoboundary₁ (crossedProjectionRatio h₁ h₂) := by
  rw [exists_conjAct_smul_eq_iff_exists_mem h₁, isMulCoboundary₁_iff]
  exact exists_congr fun a ↦ conjAct_coe_smul_eq_iff_crossedProjectionRatio h₁ h₂ a

/-- Two elements `a, b ∈ N` induce the same conjugate of a complement `D₁` if and only if
`a⁻¹ * b` lies in `N ⊓ Subgroup.center G`. -/
theorem conjAct_coe_smul_eq_iff_inv_mul_mem_center (h₁ : N.IsComplement' D₁) (a b : N) :
    ConjAct.toConjAct (a : G) • D₁ = ConjAct.toConjAct (b : G) • D₁ ↔
      ((a⁻¹ * b : N) : G) ∈ N ⊓ _root_.Subgroup.center G := by
  rw [conjAct_coe_smul_eq_iff_crossedProjectionRatio h₁ (conjAct_smul h₁ (b : G)) a,
    mem_inf, and_iff_right (a⁻¹ * b).property, _root_.Subgroup.mem_center_iff]
  refine forall_congr' fun g ↦ ?_
  rw [crossedProjectionRatio_apply, crossedProjection_conjAct_coe h₁ b g, mul_div_cancel_left]
  have hcomm : g • a / a = g • b / b ↔ g • (a⁻¹ * b) = a⁻¹ * b := by
    rw [smul_mul', smul_inv', ← div_eq_inv_mul, ← div_eq_inv_mul b a, div_eq_div_iff_mul_eq_mul,
      div_eq_div_iff_mul_eq_mul, mul_comm (g • a) b, mul_comm b (g • a), eq_comm]
  rw [hcomm, Subtype.ext_iff, coe_conjugationAction_smul, mul_inv_eq_iff_eq_mul, eq_comm]

/-- When `N ⊓ Subgroup.center G = ⊥`, any subgroup `D₂` that is `G`-conjugate to a complement `D₁`
of an abelian normal subgroup `N` is obtained from `D₁` by conjugating by a unique `a ∈ N`. -/
theorem existsUnique_mem_conjAct_smul_eq_of_inf_center_eq_bot (h₁ : N.IsComplement' D₁)
    (hZ : N ⊓ _root_.Subgroup.center G = ⊥) (hconj : ∃ g : G, ConjAct.toConjAct g • D₁ = D₂) :
    ∃! a : N, ConjAct.toConjAct (a : G) • D₁ = D₂ := by
  obtain ⟨a, ha⟩ := (exists_conjAct_smul_eq_iff_exists_mem h₁).mp hconj
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  have hmem := (conjAct_coe_smul_eq_iff_inv_mul_mem_center h₁ b a).mp (hb.trans ha.symm)
  rwa [hZ, mem_bot, ← _root_.Subgroup.coe_one, Subtype.coe_inj, inv_mul_eq_one] at hmem

/-! ### Gaschütz's complement conjugacy theorem and Zassenhaus conjugacy -/

/-- **Gaschütz's complement conjugacy theorem (`N`-conjugator form).** Let `N` be an abelian
normal subgroup of `G`, let `H ≤ G` contain `N` with `Nat.Coprime H.index (Nat.card N)`, and let
`D₁, D₂` be complements of `N` in `G`. Then `D₁` and `D₂` are conjugate by an element of `N` if
and only if their local complements `D₁ ⊓ H` and `D₂ ⊓ H` are conjugate by an element of `H`. -/
theorem exists_mem_conjAct_smul_eq_iff_inf_of_coprime_index (h₁ : N.IsComplement' D₁)
    (h₂ : N.IsComplement' D₂) (hNH : N ≤ H) (hcop : Nat.Coprime H.index (Nat.card N)) :
    (∃ a : N, ConjAct.toConjAct (a : G) • D₁ = D₂) ↔
      ∃ x : H, ConjAct.toConjAct (x : G) • (D₁ ⊓ H) = D₂ ⊓ H := by
  rw [← exists_conjAct_smul_eq_iff_exists_mem h₁,
    exists_conjAct_smul_eq_iff_isMulCoboundary₁ h₁ h₂,
    isMulCoboundary₁_iff_restrict_of_coprime_index H hcop
      (isMulCocycle₁_crossedProjectionRatio h₁ h₂),
    isMulCoboundary₁_iff]
  have hex : (∃ x : H, ConjAct.toConjAct (x : G) • (D₁ ⊓ H) = D₂ ⊓ H) ↔
      ∃ a : N, ConjAct.toConjAct (a : G) • (D₁ ⊓ H) = D₂ ⊓ H := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨⟨a, hNH a.property⟩, ha⟩⟩
    have hloc := h₁.isLocalComplement_inf hNH
    have : (N.subgroupOf H).Normal := normal_subgroupOf
    obtain ⟨⟨a, k⟩, hxk, -⟩ := hloc.existsUnique x
    refine ⟨a, ?_⟩
    rwa [← hxk, conjAct_smul_mul_right_of_mem_normalizer _ _ (le_normalizer k.property)] at hx
  rw [hex]
  refine exists_congr fun a ↦ ?_
  have hsmul_inf :
      ConjAct.toConjAct (a : G) • (D₁ ⊓ H) = (ConjAct.toConjAct (a : G) • D₁) ⊓ H := by
    ext g
    simp only [mem_inf, mem_conjAct_smul_iff]
    have ha_mem : (a : G) ∈ H := hNH a.property
    refine and_congr_right' ⟨fun hg ↦ ?_, fun hg ↦
      H.mul_mem (H.mul_mem (H.inv_mem ha_mem) hg) ha_mem⟩
    have h1 := H.mul_mem (H.mul_mem ha_mem hg) (H.inv_mem ha_mem)
    have h2 : (a : G) * ((a : G)⁻¹ * g * a) * (a : G)⁻¹ = g := by group
    rwa [h2] at h1
  rw [hsmul_inf, inf_eq_inf_iff_crossedProjection_eq (conjAct_smul h₁ (a : G)) h₂ hNH]
  refine forall_congr' fun x ↦ ?_
  rw [_root_.Subgroup.smul_def, crossedProjection_conjAct_coe h₁ a x, crossedProjectionRatio_apply,
    mul_comm, eq_div_iff_mul_eq']

/-- **Gaschütz's complement conjugacy theorem (`G`-conjugator form).** Under `N ≤ H` and
`Nat.Coprime H.index (Nat.card N)`, two complements `D₁, D₂` of an abelian normal subgroup `N`
are conjugate in `G` if and only if `D₁ ⊓ H` and `D₂ ⊓ H` are conjugate in `H`. -/
theorem exists_conjAct_smul_eq_iff_inf_of_coprime_index (h₁ : N.IsComplement' D₁)
    (h₂ : N.IsComplement' D₂) (hNH : N ≤ H) (hcop : Nat.Coprime H.index (Nat.card N)) :
    (∃ g : G, ConjAct.toConjAct g • D₁ = D₂) ↔
      ∃ x : H, ConjAct.toConjAct (x : G) • (D₁ ⊓ H) = D₂ ⊓ H := by
  rw [exists_conjAct_smul_eq_iff_exists_mem h₁,
    exists_mem_conjAct_smul_eq_iff_inf_of_coprime_index h₁ h₂ hNH hcop]

/-- If `N ≤ H` has `[G : H]` coprime to `|N|` and any two local complements of `N` in `H` are
conjugate in `H`, then any two global complements `D₁, D₂` of `N` in `G` are conjugate by an
element of `N`. -/
theorem exists_mem_conjAct_smul_eq_of_forall_isLocalComplement (h₁ : N.IsComplement' D₁)
    (h₂ : N.IsComplement' D₂) (hNH : N ≤ H) (hcop : Nat.Coprime H.index (Nat.card N))
    (hloc : ∀ K₁ K₂ : Subgroup G, N.IsLocalComplement K₁ H → N.IsLocalComplement K₂ H →
      ∃ x : H, ConjAct.toConjAct (x : G) • K₁ = K₂) :
    ∃ a : N, ConjAct.toConjAct (a : G) • D₁ = D₂ :=
  (exists_mem_conjAct_smul_eq_iff_inf_of_coprime_index h₁ h₂ hNH hcop).mpr
    (hloc (D₁ ⊓ H) (D₂ ⊓ H) (h₁.isLocalComplement_inf hNH) (h₂.isLocalComplement_inf hNH))

/-- **Zassenhaus's conjugacy theorem for abelian normal subgroups.** Let `N` be an abelian normal
subgroup of `G` with `Nat.Coprime N.index (Nat.card N)`. Then any two complements `D₁` and `D₂`
of `N` in `G` are conjugate by an element of `N`. No finiteness of `G` is assumed. -/
theorem exists_mem_conjAct_smul_eq_of_coprime (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂)
    (hcop : Nat.Coprime N.index (Nat.card N)) :
    ∃ a : N, ConjAct.toConjAct (a : G) • D₁ = D₂ := by
  refine exists_mem_conjAct_smul_eq_of_forall_isLocalComplement h₁ h₂ le_rfl hcop
    fun K₁ K₂ hK₁ hK₂ ↦ ?_
  rw [isLocalComplement_self_left.mp hK₁, isLocalComplement_self_left.mp hK₂]
  exact ⟨1, by simp⟩

end Abelian

end IsComplement'

/-! ### Gaschütz's Sylow local-to-global complementation theorems -/

/-- **Gaschütz's Sylow complementation criterion for normal `p`-subgroups.** In a finite group
`G`, an abelian normal `p`-subgroup `N` admits a global complement in `G` if and only if `N`
admits a local complement in a Sylow `p`-subgroup `P` of `G`. -/
theorem exists_isComplement'_iff_isLocalComplement_sylow_of_isPGroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {N : Subgroup G} [N.Normal]
    [IsMulCommutative N] (hNp : IsPGroup p N) (P : Sylow p G) :
    (∃ D : Subgroup G, N.IsComplement' D) ↔ ∃ K : Subgroup G, N.IsLocalComplement K P := by
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨D ⊓ P, hD.isLocalComplement_inf (hNp.le_sylow_of_normal P)⟩,
    fun ⟨K, hK⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := hNp.exists_card_eq
  exact hK.exists_isComplement'_of_coprime_index
    (hk ▸ Nat.Prime.coprime_pow_of_not_dvd Fact.out P.not_dvd_index)

private lemma IsComplement'.exists_isLocalComplement_inf_sylow {G : Type*} [Group G] [Finite G]
    {N D : Subgroup G} [N.Normal] (hD : N.IsComplement' D) {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) : ∃ K : Subgroup G, (N ⊓ P).IsLocalComplement K P := by
  let Q₀ : Sylow p D := default
  obtain ⟨P₁, hQ₀P₁⟩ := (Q₀.isPGroup.map D.subtype).exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P₁ P
  let D' : Subgroup G := ConjAct.toConjAct g • D
  have hD' : N.IsComplement' D' := IsComplement'.conjAct_smul hD g
  let K : Subgroup G := D' ⊓ (g • P₁ : Sylow p G)
  have hNP_le : N ⊓ (g • P₁ : Sylow p G) ≤ (g • P₁ : Sylow p G) := inf_le_right
  have hK_le : K ≤ (g • P₁ : Sylow p G) := inf_le_right
  have hdisj : Disjoint (N ⊓ (g • P₁ : Sylow p G)) K :=
    (hD'.disjoint.mono_left inf_le_left).mono_right inf_le_left
  have hK_ge : p ^ (Nat.card D).factorization p ≤ Nat.card K := by
    let Q₁ : Subgroup G := (Q₀.map D.subtype).map (MulAut.conj g : G →* G)
    have hQ₁_le : Q₁ ≤ K := le_inf
      ((map_mono (map_subtype_le Q₀.toSubgroup)).trans (map_conj_eq_conjAct_smul g D).le)
      (by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact map_mono hQ₀P₁)
    have hQ₁_card : Nat.card Q₁ = p ^ (Nat.card D).factorization p := by
      rw [card_map_of_injective (MulAut.conj g).injective,
        card_map_of_injective D.subtype_injective, Q₀.card_eq_multiplicity]
    exact hQ₁_card ▸ Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hQ₁_le)
  have hNP_ge : p ^ (Nat.card N).factorization p ≤
      Nat.card (N ⊓ (g • P₁ : Sylow p G) : Subgroup G) := by
    let S : Sylow p N := default
    obtain ⟨P₂, hSP₂⟩ := (S.isPGroup.map N.subtype).exists_le_sylow
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G P₂ (g • P₁)
    let S₁ : Subgroup G := (S.map N.subtype).map (MulAut.conj c : G →* G)
    have hS₁_le : S₁ ≤ N ⊓ (g • P₁ : Sylow p G) := le_inf
      ((map_mono (map_subtype_le S.toSubgroup)).trans (Normal.map_conj_eq N c).le)
      (by rw [← hc, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; exact map_mono hSP₂)
    have hS₁_card : Nat.card S₁ = p ^ (Nat.card N).factorization p := by
      rw [card_map_of_injective (MulAut.conj c).injective,
        card_map_of_injective N.subtype_injective, S.card_eq_multiplicity]
    exact hS₁_card ▸ Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hS₁_le)
  have hnorm_sub : ((N ⊓ (g • P₁ : Sylow p G)).subgroupOf (g • P₁ : Sylow p G)).Normal := by
    have heq : (N ⊓ (g • P₁ : Sylow p G)).subgroupOf (g • P₁ : Sylow p G) =
        N.subgroupOf (g • P₁ : Sylow p G) := by ext x; simp
    rw [heq]; infer_instance
  refine ⟨K, (isLocalComplement_iff_isComplement'_subgroupOf hNP_le hK_le).mpr ?_⟩
  have hdisj_sub : Disjoint
      ((N ⊓ (g • P₁ : Sylow p G)).subgroupOf (g • P₁ : Sylow p G))
      (K.subgroupOf (g • P₁ : Sylow p G)) := by
    rw [disjoint_iff] at hdisj ⊢
    rw [subgroupOf, subgroupOf, ← comap_inf, hdisj, comap_subtype, bot_subgroupOf]
  refine isComplement'_of_card_mul_and_disjoint (le_antisymm ?_ ?_) hdisj_sub
  · rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective _ (mul_injective_of_disjoint hdisj_sub)
  · rw [Nat.card_congr (subgroupOfEquivOfLe hNP_le).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hK_le).toEquiv,
      (g • P₁).card_eq_multiplicity, ← hD.card_mul_card,
      Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', FunLike.coe_add, Pi.add_apply,
      pow_add]
    exact Nat.mul_le_mul hNP_ge hK_ge

attribute [local instance] conjugationAction in
/-- **Gaschütz's Sylow local-to-global complementation theorem (`TFAE`).** For an abelian normal
subgroup `N` of a finite group `G`, the following three assertions are equivalent:
1. `N` admits a global complement in `G`;
2. for every prime `p` dividing `Nat.card N` and every Sylow `p`-subgroup `P` of `G`, `N ⊓ P`
   admits a local complement in `P`;
3. for every prime `p` dividing `Nat.card N`, there exists a Sylow `p`-subgroup `P` of `G` in
   which `N ⊓ P` admits a local complement. -/
theorem exists_isComplement'_sylow_tfae {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] :
    List.TFAE
      [∃ D : Subgroup G, N.IsComplement' D,
       ∀ p : ℕ, p.Prime → p ∣ Nat.card N →
         ∀ P : Sylow p G, ∃ K : Subgroup G, (N ⊓ P).IsLocalComplement K P,
       ∀ p : ℕ, p.Prime → p ∣ Nat.card N →
         ∃ (P : Sylow p G) (K : Subgroup G), (N ⊓ P).IsLocalComplement K P] := by
  tfae_have 1 → 2
  | ⟨D, hD⟩, p, hp, _, P =>
    let _ : Fact p.Prime := ⟨hp⟩
    IsComplement'.exists_isLocalComplement_inf_sylow hD P
  tfae_have 2 → 3
  | h2, p, hp, hpN => ⟨default, h2 p hp hpN default⟩
  tfae_have 3 → 1
  | h3 => by
    classical
    let ps := (Nat.card N).primeFactors
    have hNp_exists (p : ps) :
        ∃ c : G → N, IsMulCocycle₁ c ∧
          (∀ x : N, (x : G) ∈ (default : Sylow p.val N).map N.subtype → c x = x) ∧
          (∀ q : ps, q ≠ p → ∀ y : N,
            (y : G) ∈ (default : Sylow q.val N).map N.subtype → c y = 1) := by
      have hp : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
      have hpN : p.val ∣ Nat.card N := Nat.dvd_of_mem_primeFactors p.property
      let _ : Fact p.val.Prime := ⟨hp⟩
      let S : Sylow p.val N := default
      have hS_norm : S.Normal := inferInstance
      let _ : Unique (Sylow p.val N) := Sylow.unique_of_normal S hS_norm
      have _ : S.Characteristic := Sylow.characteristic_of_normal S hS_norm
      let Np : Subgroup G := S.map N.subtype
      have _ : Np.Normal := inferInstance
      have hNp_le : Np ≤ N := map_subtype_le S.toSubgroup
      have _ : IsMulCommutative Np :=
        ⟨⟨fun a b ↦ Subtype.ext <| by
          simpa only [_root_.Subgroup.coe_mul] using
            congrArg Subtype.val (mul_comm (⟨a, hNp_le a.property⟩ : N) ⟨b, hNp_le b.property⟩)⟩⟩
      have hNp_pgroup : IsPGroup p.val Np := S.isPGroup.map N.subtype
      obtain ⟨P, K, hPK⟩ := h3 p.val hp hpN
      have hNP_eq : N ⊓ (P : Subgroup G) = Np := by
        refine le_antisymm ?_ (le_inf hNp_le (hNp_pgroup.le_sylow_of_normal P))
        obtain ⟨S', hS'⟩ := (P.isPGroup.to_inf_right (H := N)).comap_subtype.exists_le_sylow
        rw [Subsingleton.elim S' S] at hS'
        exact (map_subgroupOf_eq_of_le inf_le_left).symm.le.trans (map_mono hS')
      rw [hNP_eq] at hPK
      obtain ⟨Dp, hDp⟩ :=
        (exists_isComplement'_iff_isLocalComplement_sylow_of_isPGroup hNp_pgroup P).mpr ⟨K, hPK⟩
      let c : G → N := fun g ↦ _root_.Subgroup.inclusion hNp_le (hDp.crossedProjection g)
      have hc : IsMulCocycle₁ c := by
        intro g k
        have hsmul (u : Np) :
            _root_.Subgroup.inclusion hNp_le (g • u) = g • _root_.Subgroup.inclusion hNp_le u :=
          Subtype.ext (by simp [coe_conjugationAction_smul])
        simp only [c, hDp.isMulCocycle₁_crossedProjection g k, map_mul, hsmul]
      refine ⟨c, hc, fun x hx ↦ ?_, fun q hqp y hy ↦ ?_⟩
      · apply Subtype.ext
        simpa [c] using congrArg Subtype.val (hDp.crossedProjection_coe ⟨x, hx⟩)
      · have hq : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
        have hqp_ne : q.val ≠ p.val := fun h ↦ hqp (Subtype.ext h)
        let φ : N →* N :=
          { toFun := fun z ↦ c z
            map_one' := by simp [map_one_of_isMulCocycle₁ hc]
            map_mul' := fun z₁ z₂ ↦ by
              have := hc z₁ z₂
              rw [_root_.Subgroup.coe_mul] at *
              rw [this, conjugationAction_coe_smul, mul_comm] }
        have hyS : y ∈ (default : Sylow q.val N) := by
          rcases hy with ⟨y', hy', hy'eq⟩
          exact (Subtype.ext hy'eq : y' = y) ▸ hy'
        obtain ⟨k, hk⟩ := (default : Sylow q.val N).isPGroup ⟨y, hyS⟩
        have hpow_q : (φ y) ^ (q.val ^ k) = 1 := by
          have hyk : y ^ (q.val ^ k) = 1 := by
            simpa using congrArg (Subtype.val : ↥(default : Sylow q.val N) → N) hk
          rw [← map_pow, hyk, map_one]
        obtain ⟨m, hm⟩ := hNp_pgroup (hDp.crossedProjection y)
        have hpow_p : (φ y) ^ (p.val ^ m) = 1 := by
          change (_root_.Subgroup.inclusion hNp_le (hDp.crossedProjection y)) ^ (p.val ^ m) = 1
          rw [← map_pow, hm, map_one]
        have hcop_qp : Nat.Coprime (q.val ^ k) (p.val ^ m) :=
          ((Nat.coprime_primes hq hp).mpr hqp_ne).pow k m
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp
          (hcop_qp.gcd_eq_one ▸
            Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow_q) (orderOf_dvd_of_pow_eq_one hpow_p)))
    choose cp hcp_cocycle hcp_self hcp_other using hNp_exists
    let c : G → N := fun g ↦ ∏ p : ps, cp p g
    have hc : IsMulCocycle₁ c := by
      intro g k
      have hsmul_prod : g • (∏ p : ps, cp p k) = ∏ p : ps, g • cp p k :=
        map_prod (MulDistribMulAction.toMonoidHom N g) (fun p : ps ↦ cp p k) Finset.univ
      simp only [c, fun p ↦ hcp_cocycle p g k, Finset.prod_mul_distrib, hsmul_prod]
    let φ : N →* N :=
      { toFun := fun z ↦ c z
        map_one' := by simp [map_one_of_isMulCocycle₁ hc]
        map_mul' := fun z₁ z₂ ↦ by
          have := hc z₁ z₂
          rw [_root_.Subgroup.coe_mul] at *
          rw [this, conjugationAction_coe_smul, mul_comm] }
    let M : Subgroup N := φ.eqLocus (MonoidHom.id N)
    have hM_top : M = ⊤ := by
      apply eq_top_of_card_eq
      refine Nat.dvd_antisymm M.card_subgroup_dvd_card ?_
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro q k hq hqk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      have hq_mem : q ∈ ps :=
        Nat.mem_primeFactors.mpr ⟨hq, (dvd_pow_self q hk0).trans hqk, Nat.card_pos.ne'⟩
      let _ : Fact q.Prime := ⟨hq⟩
      let Sq : Sylow q N := default
      have hSq_le : (Sq : Subgroup N) ≤ M := by
        intro y hy
        change c y = y
        have hy_map : (y : G) ∈ Sq.map N.subtype := mem_map_of_mem N.subtype hy
        dsimp only [c]
        rw [Finset.prod_eq_single ⟨q, hq_mem⟩]
        · exact hcp_self ⟨q, hq_mem⟩ y hy_map
        · exact fun p _ hpq ↦ hcp_other p ⟨q, hq_mem⟩ hpq.symm y hy_map
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      exact (Sq.pow_dvd_card_of_pow_dvd_card hqk).trans (card_dvd_of_le hSq_le)
    exact N.exists_complement_iff_crossedProjection.mpr
      ⟨c, hc, fun n ↦ (SetLike.ext_iff.mp hM_top n).mpr (mem_top n)⟩
  tfae_finish

/-- **Gaschütz's Sylow local-to-global complementation theorem (`iff` form).** An abelian normal
subgroup `N` of a finite group `G` admits a complement in `G` if and only if for every prime `p`
dividing `Nat.card N` and every Sylow `p`-subgroup `P` of `G`, `N ⊓ P` admits a local complement
in `P`. -/
theorem exists_isComplement'_iff_forall_sylow_isLocalComplement {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] [IsMulCommutative N] :
    (∃ D : Subgroup G, N.IsComplement' D) ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card N →
        ∀ P : Sylow p G, ∃ K : Subgroup G, (N ⊓ P).IsLocalComplement K P :=
  exists_isComplement'_sylow_tfae N _ (.head _) _ (.tail _ (.head _))

/-! ### Non-vacuity and sharpness witnesses -/

/-- **Positive non-vacuity witness on `Equiv.Perm (Fin 3)`.** In the nontrivial symmetric group
`S₃`, the abelian normal subgroup `A₃` of order `3` and index `2` admits two distinct point
stabilizer complements `D₁ ≠ D₂` that are conjugated into one another by a unique element
`a ∈ A₃`. -/
theorem existsUnique_alternatingGroup_fin_three_conjAct_smul_eq :
    ∃ D₁ D₂ : Subgroup (Equiv.Perm (Fin 3)),
      (alternatingGroup (Fin 3)).IsComplement' D₁ ∧
      (alternatingGroup (Fin 3)).IsComplement' D₂ ∧
      D₁ ≠ D₂ ∧
      ∃! a : alternatingGroup (Fin 3),
        ConjAct.toConjAct (a : Equiv.Perm (Fin 3)) • D₁ = D₂ := by
  let _ := conjugationAction (alternatingGroup (Fin 3))
  have hcomm : ∀ a b : Equiv.Perm (Fin 3),
      Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b = b * a := by decide
  have : IsMulCommutative (alternatingGroup (Fin 3)) :=
    ⟨⟨fun a b ↦ Subtype.ext (hcomm a.val b.val
      (Equiv.Perm.mem_alternatingGroup.mp a.property)
        (Equiv.Perm.mem_alternatingGroup.mp b.property))⟩⟩
  let N : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  let D₁ : Subgroup (Equiv.Perm (Fin 3)) :=
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
  let D₂ : Subgroup (Equiv.Perm (Fin 3)) :=
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
  have h₁ : N.IsComplement' D₁ := by
    apply isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_def]
      have hdec : ∀ x : Equiv.Perm (Fin 3),
          Equiv.Perm.sign x = 1 → x (2 : Fin 3) = 2 → x = 1 := by decide
      exact fun x hxN hxD₁ ↦ hdec x (Equiv.Perm.mem_alternatingGroup.mp hxN) hxD₁
    · rw [Set.eq_univ_iff_forall]
      have hdec : ∀ g : Equiv.Perm (Fin 3),
          ∃ n : Equiv.Perm (Fin 3), Equiv.Perm.sign n = 1 ∧ (n⁻¹ * g) (2 : Fin 3) = 2 := by decide
      intro g
      obtain ⟨n, hn, hg2⟩ := hdec g
      exact ⟨n, Equiv.Perm.mem_alternatingGroup.mpr hn, n⁻¹ * g, hg2, mul_inv_cancel_left n g⟩
  have h₂ : N.IsComplement' D₂ := by
    apply isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_def]
      have hdec : ∀ x : Equiv.Perm (Fin 3),
          Equiv.Perm.sign x = 1 → x (0 : Fin 3) = 0 → x = 1 := by decide
      exact fun x hxN hxD₂ ↦ hdec x (Equiv.Perm.mem_alternatingGroup.mp hxN) hxD₂
    · rw [Set.eq_univ_iff_forall]
      have hdec : ∀ g : Equiv.Perm (Fin 3),
          ∃ n : Equiv.Perm (Fin 3), Equiv.Perm.sign n = 1 ∧ (n⁻¹ * g) (0 : Fin 3) = 0 := by decide
      intro g
      obtain ⟨n, hn, hg0⟩ := hdec g
      exact ⟨n, Equiv.Perm.mem_alternatingGroup.mpr hn, n⁻¹ * g, hg0, mul_inv_cancel_left n g⟩
  have hne : D₁ ≠ D₂ := by
    intro heq
    have hswap1 : Equiv.swap (0 : Fin 3) 1 ∈ D₁ := by decide
    have hswap2 : Equiv.swap (0 : Fin 3) 1 ∈ D₂ := by rwa [← heq]
    have h0 : (Equiv.swap (0 : Fin 3) 1) (0 : Fin 3) = 0 := hswap2
    exact absurd h0 (by decide)
  have hZ : N ⊓ center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    have hdec : ∀ x : Equiv.Perm (Fin 3),
        Equiv.Perm.sign x = 1 →
          (∀ g : Equiv.Perm (Fin 3), g * x = x * g) → x = 1 := by decide
    intro x hx
    exact mem_bot.mpr (hdec x (Equiv.Perm.mem_alternatingGroup.mp hx.1) (mem_center_iff.mp hx.2))
  have hcop : Nat.Coprime N.index (Nat.card N) := by
    have hcardN : Nat.card N = 3 := by rw [Nat.card_eq_fintype_card]; decide
    have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    have hmul := N.index_mul_card
    rw [hcardN, hcardG] at hmul
    have hidx : N.index = 2 := by omega
    rw [hidx, hcardN]; decide
  obtain ⟨a, ha⟩ := IsComplement'.exists_mem_conjAct_smul_eq_of_coprime h₁ h₂ hcop
  exact ⟨D₁, D₂, h₁, h₂, hne,
    IsComplement'.existsUnique_mem_conjAct_smul_eq_of_inf_center_eq_bot h₁ hZ ⟨a, ha⟩⟩

attribute [local instance] conjugationAction in
/-- **Negative witness on the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`.** When the
coprimality hypothesis `Nat.Coprime N.index (Nat.card N)` is dropped (`N.index = 2` and
`Nat.card N = 2`), an abelian normal subgroup `N` can admit two complements `D₁` and `D₂` that
are not conjugate in `G`, so `IsComplement'.crossedProjectionRatio h₁ h₂` is a multiplicative
`1`-cocycle that is not a `1`-coboundary. -/
theorem exists_kleinFour_isComplement'_not_conjAct_smul_eq :
    ∃ (N D₁ D₂ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)))
      (h₁ : N.IsComplement' D₁) (h₂ : N.IsComplement' D₂),
      IsMulCocycle₁ (IsComplement'.crossedProjectionRatio h₁ h₂) ∧
        ¬ IsMulCoboundary₁ (IsComplement'.crossedProjectionRatio h₁ h₂) ∧
        ¬ ∃ g : Multiplicative (ZMod 2 × ZMod 2), ConjAct.toConjAct g • D₁ = D₂ := by
  let N : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
    { carrier := {x | (Multiplicative.toAdd x).2 = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.snd_add] at ha hb ⊢; rw [ha, hb, add_zero]
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, toAdd_inv, Prod.snd_neg] at ha ⊢; rw [ha, neg_zero] }
  let D₁ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
    { carrier := {x | (Multiplicative.toAdd x).1 = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.fst_add] at ha hb ⊢; rw [ha, hb, add_zero]
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, toAdd_inv, Prod.fst_neg] at ha ⊢; rw [ha, neg_zero] }
  let D₂ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
    { carrier := {x | (Multiplicative.toAdd x).1 = (Multiplicative.toAdd x).2}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.fst_add, Prod.snd_add] at ha hb ⊢
        rw [ha, hb]
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, toAdd_inv, Prod.fst_neg, Prod.snd_neg] at ha ⊢; rw [ha] }
  have h₁ : N.IsComplement' D₁ := by
    refine isComplement'_of_disjoint_and_mul_eq_univ
      (disjoint_def.mpr fun {x} (hxN : (Multiplicative.toAdd x).2 = 0)
        (hxD₁ : (Multiplicative.toAdd x).1 = 0) ↦
          Multiplicative.toAdd.injective (Prod.ext hxD₁ hxN)) ?_
    refine Set.eq_univ_iff_forall.mpr fun g ↦
      ⟨Multiplicative.ofAdd ((Multiplicative.toAdd g).1, 0), rfl,
        Multiplicative.ofAdd (0, (Multiplicative.toAdd g).2), rfl, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd g).1, 0) *
      Multiplicative.ofAdd (0, (Multiplicative.toAdd g).2) = g
    rw [← ofAdd_add]; simp
  have h₂ : N.IsComplement' D₂ := by
    refine isComplement'_of_disjoint_and_mul_eq_univ
      (disjoint_def.mpr fun {x} (hxN : (Multiplicative.toAdd x).2 = 0)
        (hxD₂ : (Multiplicative.toAdd x).1 = (Multiplicative.toAdd x).2) ↦
          Multiplicative.toAdd.injective (Prod.ext (hxD₂.trans hxN) hxN)) ?_
    refine Set.eq_univ_iff_forall.mpr fun g ↦
      ⟨Multiplicative.ofAdd ((Multiplicative.toAdd g).1 - (Multiplicative.toAdd g).2, 0), rfl,
        Multiplicative.ofAdd ((Multiplicative.toAdd g).2, (Multiplicative.toAdd g).2), rfl, ?_⟩
    change Multiplicative.ofAdd ((Multiplicative.toAdd g).1 - (Multiplicative.toAdd g).2, 0) *
      Multiplicative.ofAdd ((Multiplicative.toAdd g).2, (Multiplicative.toAdd g).2) = g
    rw [← ofAdd_add]; simp
  have hnot_conj :
      ¬ ∃ g : Multiplicative (ZMod 2 × ZMod 2), ConjAct.toConjAct g • D₁ = D₂ := by
    rintro ⟨g, hg⟩
    rw [conjAct_pointwise_smul_eq_self (le_normalizer_of_normal (mem_top g))] at hg
    have hmem1 : Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ∈ D₁ := rfl
    have hmem2 : Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ∈ D₂ := by rwa [← hg]
    exact zero_ne_one (hmem2 : (0 : ZMod 2) = 1)
  exact ⟨N, D₁, D₂, h₁, h₂, IsComplement'.isMulCocycle₁_crossedProjectionRatio h₁ h₂,
    mt (IsComplement'.exists_conjAct_smul_eq_iff_isMulCoboundary₁ h₁ h₂).mpr hnot_conj, hnot_conj⟩

end PaperLib.Subgroup
