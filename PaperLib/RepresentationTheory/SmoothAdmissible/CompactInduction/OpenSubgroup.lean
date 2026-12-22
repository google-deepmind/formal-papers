module

public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.Basic

/-!
# Open-Subgroup Compact Induction and Left Frobenius Reciprocity

This module develops the open-subgroup structure of compact smooth induction and establishes Left
Frobenius Reciprocity.

When `U` is an open subgroup of a topological group `G` and `σ` is a smooth `U`-representation,
right-smoothness is automatic for left-`U`-equivariant functions supported on finitely many right
cosets in `U \ G`. Extension by zero `Representation.compactSmoothIndSingle` spans
`compactSmoothInd U.toSubgroup σ` across any right-coset section, and precomposition with
`compactSmoothIndSingle` yields Left Frobenius Reciprocity
`Representation.compactSmoothIndFrobeniusEquiv` into arbitrary (not necessarily smooth)
`G`-representations.

## Main declarations

* `Representation.mem_compactSmoothIndSubmodule_open_iff_exists_finset`,
  `Representation.finite_image_rightCoset_support`,
  `Representation.mem_compactSmoothIndSubmodule_open_iff`: right-coset support characterizations of
  `compactSmoothIndSubmodule U.toSubgroup σ` for an open subgroup `U` and smooth `σ`.
* `Representation.compactSmoothIndSingle`, `Representation.compactSmoothIndSingle_injective`:
  extension by zero outside `U` and its injectivity.
* `Representation.finite_support_section_compactSmoothInd`,
  `Representation.compactSmoothInd_eq_finsum_section`: finite right-coset section decomposition of
  `compactSmoothInd U.toSubgroup σ`.
* `Representation.compactSmoothIndFrobeniusEquiv`: Left Frobenius Reciprocity for compact smooth
  induction from an open subgroup.
-/

public section

namespace Representation

/-! ### Open-subgroup coset structure, extension by zero, and Left Frobenius Reciprocity -/

section RightCosetShift

variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private def rightCosetShift (H : Subgroup G) (x : G) :
    Quotient (QuotientGroup.rightRel H) → Quotient (QuotientGroup.rightRel H) :=
  Quotient.map' (fun g ↦ g * x) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    rwa [show b * x * (a * x)⁻¹ = b * a⁻¹ by group]

private theorem rightCosetShift_bijective (H : Subgroup G) (x : G) :
    Function.Bijective (rightCosetShift H x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨rightCosetShift H x⁻¹, fun q ↦ ?_, fun q ↦ ?_⟩
  · induction q using Quotient.inductionOn with | h _ => exact Quotient.sound (by simp)
  · induction q using Quotient.inductionOn with | h _ => exact Quotient.sound (by simp)

private noncomputable def frobeniusLeftSummand [TopologicalSpace G] (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} {ρ : Representation k G V}
    (ψ : IntertwiningMap σ (ρ.comp U.toSubgroup.subtype))
    (f : compactSmoothIndSubmodule U.toSubgroup σ)
    (q : Quotient (QuotientGroup.rightRel U.toSubgroup)) : V :=
  Quotient.liftOn q (fun g ↦ ρ g⁻¹ (ψ ((f : G → W) g))) fun a b hab ↦ by
    let u : U.toSubgroup := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp hab⟩
    have hfb : (f : G → W) b = σ u ((f : G → W) a) := by
      simpa only [u, inv_mul_cancel_right] using compactSmoothIndSubmodule_apply_mul_left f u a
    calc
      ρ a⁻¹ (ψ ((f : G → W) a))
        = ρ a⁻¹ (ρ (u : G)⁻¹ (ρ (u : G) (ψ ((f : G → W) a)))) := by rw [inv_self_apply]
      _ = ρ b⁻¹ (ρ (u : G) (ψ ((f : G → W) a))) := by
            rw [← mul_apply_eq_comp, ← map_mul]; congr 1; dsimp only [u]; group
      _ = ρ b⁻¹ (ψ (σ u ((f : G → W) a))) :=
            congrArg (ρ b⁻¹) (IntertwiningMap.isIntertwining _ _ ψ u ((f : G → W) a)).symm
      _ = ρ b⁻¹ (ψ ((f : G → W) b)) := by rw [← hfb]

private theorem frobeniusLeftSummand_mk [TopologicalSpace G] (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} {ρ : Representation k G V}
    (ψ : IntertwiningMap σ (ρ.comp U.toSubgroup.subtype))
    (f : compactSmoothIndSubmodule U.toSubgroup σ) (g : G) :
    frobeniusLeftSummand U ψ f (Quotient.mk (QuotientGroup.rightRel U.toSubgroup) g) =
      ρ g⁻¹ (ψ ((f : G → W) g)) := rfl

end RightCosetShift

section OpenSubgroupCompactInd

variable {k G V W : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private theorem exists_finset_rightCoset_cover_of_compact (U : OpenSubgroup G) {C : Set G}
    (hC : IsCompact C) :
    ∃ s : Finset G, C ⊆ ⋃ g ∈ s, (fun u : G ↦ u * g) '' (U : Set G) :=
  hC.elim_finite_subcover (fun c : G ↦ (fun u : G ↦ u * c) '' (U : Set G))
    (fun c ↦ isOpenMap_mul_right c (U : Set G) U.isOpen)
    (fun c _ ↦ Set.mem_iUnion.mpr ⟨c, 1, U.one_mem, one_mul c⟩)

private theorem auto_rightSmooth_of_finset_cosets (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) {f : G → W}
    (hf : ∀ (u : U.toSubgroup) (g : G), f ((u : G) * g) = σ u (f g))
    (s : Finset G) (hsupp : Function.support f ⊆ ⋃ g ∈ s, (fun u : G ↦ u * g) '' (U : Set G)) :
    ∃ W₀ : OpenSubgroup G, ∀ x ∈ W₀, ∀ g : G, f (g * x) = f g := by
  let V₀ : s → OpenSubgroup U.toSubgroup := fun g ↦
    ⟨σ.stabilizer (f g.val), (isSmooth_iff σ).mp hσ (f g.val)⟩
  let V' : s → OpenSubgroup G := fun g ↦
    ⟨(V₀ g).toSubgroup.map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtypeVal _ (V₀ g).isOpen⟩
  let W_i : s → OpenSubgroup G := fun g ↦
    (V' g).comap (MulAut.conj g.val) (IsTopologicalGroup.continuous_conj g.val)
  let W₀ : OpenSubgroup G := OpenSubgroup.iInfOfFinite W_i
  have hstep : ∀ {x : G}, x ∈ W₀ → ∀ {g : G}, ∀ i : s,
      g ∈ (fun u : G ↦ u * i.val) '' (U : Set G) →
      g * x ∈ (fun u : G ↦ u * i.val) '' (U : Set G) ∧ f (g * x) = f g := by
    rintro x hx _ i ⟨u, huU, rfl⟩
    have hx_i : x ∈ W_i i := OpenSubgroup.iInfOfFinite_le W_i i hx
    have hconj : i.val * x * i.val⁻¹ ∈ V' i := by
      change (MulAut.conj i.val) x ∈ V' i at hx_i; rwa [MulAut.conj_apply] at hx_i
    rcases hconj with ⟨v, hvV, hv_eq⟩
    have hgx : u * i.val * x = (u * (v : G)) * i.val := by rw [show (v : G) = _ from hv_eq]; group
    refine ⟨⟨u * (v : G), U.mul_mem huU v.property, hgx.symm⟩, ?_⟩
    let u' : U.toSubgroup := ⟨u, huU⟩
    rw [hgx, show (u * (v : G) : G) = ((u' * v : U.toSubgroup) : G) from rfl,
      hf (u' * v) i.val, map_mul, mul_apply_eq_comp, mem_stabilizer.mp hvV, ← hf u' i.val]
  refine ⟨W₀, fun x hx g ↦ ?_⟩
  by_cases hg : g ∈ ⋃ b ∈ s, (fun u : G ↦ u * b) '' (U : Set G)
  · rcases Set.mem_iUnion₂.mp hg with ⟨b, hbs, hgb⟩; exact (hstep hx ⟨b, hbs⟩ hgb).2
  · have hgx : g * x ∉ ⋃ b ∈ s, (fun u : G ↦ u * b) '' (U : Set G) := fun hgx_mem ↦ by
      rcases Set.mem_iUnion₂.mp hgx_mem with ⟨b, hbs, hgxb⟩
      have hg_mem := (hstep (W₀.inv_mem hx) ⟨b, hbs⟩ hgxb).1
      rw [mul_inv_cancel_right] at hg_mem; exact hg (Set.mem_iUnion₂.mpr ⟨b, hbs, hg_mem⟩)
    rw [Function.notMem_support.mp fun hm ↦ hgx (hsupp hm),
      Function.notMem_support.mp fun hm ↦ hg (hsupp hm)]

/-- For an open subgroup `U ≤ G` and a smooth `U`-representation `σ`, a left-`U`-equivariant
function `f : G → W` belongs to `compactSmoothIndSubmodule U.toSubgroup σ` if and only if its
support is contained in a finite union of right cosets of `U` (right-smoothness is automatic). -/
theorem mem_compactSmoothIndSubmodule_open_iff_exists_finset (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) {f : G → W}
    (hf : ∀ (u : U.toSubgroup) (g : G), f ((u : G) * g) = σ u (f g)) :
    f ∈ compactSmoothIndSubmodule U.toSubgroup σ ↔
      ∃ s : Finset G, Function.support f ⊆ ⋃ g ∈ s, (fun u : G ↦ u * g) '' (U : Set G) := by
  rw [mem_compactSmoothIndSubmodule_iff, mem_smoothIndSubmodule_iff]
  refine ⟨fun ⟨_, C, hC, hsupp⟩ ↦ ?_, fun ⟨s, hsupp⟩ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := exists_finset_rightCoset_cover_of_compact U hC
    refine ⟨s, fun g hg ↦ ?_⟩
    rcases Set.mem_mul.mp (hsupp hg) with ⟨u, huU, c, hcC, rfl⟩
    rcases Set.mem_iUnion₂.mp (hs hcC) with ⟨b, hbs, u', hu'U, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨b, hbs, u * u', U.mul_mem huU hu'U, mul_assoc u u' b⟩
  · refine ⟨⟨hf, auto_rightSmooth_of_finset_cosets U hσ hf s hsupp⟩,
      (s : Set G), s.finite_toSet.isCompact, fun g hg ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hsupp hg) with ⟨b, hbs, u, huU, rfl⟩
    exact Set.mem_mul.mpr ⟨u, huU, b, hbs, rfl⟩

/-- Every element of `compactSmoothIndSubmodule U.toSubgroup σ` is supported on finitely many
right cosets in `U \ G`. -/
theorem finite_image_rightCoset_support (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    (Quotient.mk (QuotientGroup.rightRel U.toSubgroup) '' Function.support (f : G → W)).Finite := by
  obtain ⟨_, C, hC, hsupp⟩ := mem_compactSmoothIndSubmodule_iff.mp f.property
  obtain ⟨s, hs⟩ := exists_finset_rightCoset_cover_of_compact U hC
  refine (s.finite_toSet.image (Quotient.mk (QuotientGroup.rightRel U.toSubgroup))).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  rcases Set.mem_mul.mp (hsupp hg) with ⟨u, huU, c, hcC, rfl⟩
  rcases Set.mem_iUnion₂.mp (hs hcC) with ⟨b, hbs, u', hu'U, rfl⟩
  exact ⟨b, hbs, Quotient.sound (QuotientGroup.rightRel_apply.mpr
    (by rw [show u * (u' * b) * b⁻¹ = u * u' by group]; exact U.mul_mem huU hu'U))⟩

/-- For an open subgroup `U ≤ G` and a smooth `U`-representation `σ`, a left-`U`-equivariant
function `f : G → W` belongs to `compactSmoothIndSubmodule U.toSubgroup σ` if and only if the
image of its support in the right-coset quotient `U \ G` is finite. -/
theorem mem_compactSmoothIndSubmodule_open_iff (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) {f : G → W}
    (hf : ∀ (u : U.toSubgroup) (g : G), f ((u : G) * g) = σ u (f g)) :
    f ∈ compactSmoothIndSubmodule U.toSubgroup σ ↔
      (Quotient.mk (QuotientGroup.rightRel U.toSubgroup) '' Function.support f).Finite := by
  refine ⟨fun hmem ↦ finite_image_rightCoset_support U ⟨f, hmem⟩, fun hfin ↦ ?_⟩
  classical
  rw [mem_compactSmoothIndSubmodule_open_iff_exists_finset U hσ hf]
  refine ⟨hfin.toFinset.image Quotient.out, fun g hg ↦ ?_⟩
  let q : Quotient (QuotientGroup.rightRel U.toSubgroup) :=
    Quotient.mk (QuotientGroup.rightRel U.toSubgroup) g
  exact Set.mem_iUnion₂.mpr ⟨q.out,
    Finset.mem_image_of_mem Quotient.out (hfin.mem_toFinset.mpr ⟨g, hg, rfl⟩),
    g * q.out⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q)),
    inv_mul_cancel_right g q.out⟩

private noncomputable def compactSmoothIndSingleFun (U : OpenSubgroup G)
    (σ : Representation k U.toSubgroup W) (w : W) (g : G) : W := by
  classical exact if hg : g ∈ U then σ ⟨g, hg⟩ w else 0

private theorem compactSmoothIndSingleFun_mem (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (w : W) :
    compactSmoothIndSingleFun U σ w ∈ compactSmoothIndSubmodule U.toSubgroup σ := by
  classical
  have hL : ∀ (u : U.toSubgroup) (g : G),
      compactSmoothIndSingleFun U σ w ((u : G) * g) = σ u (compactSmoothIndSingleFun U σ w g) := by
    intro u g; dsimp only [compactSmoothIndSingleFun]
    by_cases hg : g ∈ U
    · have hug : (u : G) * g ∈ U := U.mul_mem u.property hg
      rw [dite_eq_left hug, dite_eq_left hg,
        show (⟨(u : G) * g, hug⟩ : U.toSubgroup) = u * ⟨g, hg⟩ from rfl, map_mul, mul_apply_eq_comp]
    · have hug : (u : G) * g ∉ U :=
        fun hm ↦ hg ((U.toSubgroup.mul_mem_cancel_left u.property).mp hm)
      rw [dite_eq_right hug, dite_eq_right hg, map_zero]
  refine (mem_compactSmoothIndSubmodule_open_iff_exists_finset U hσ hL).mpr ⟨{1}, fun g hg ↦ ?_⟩
  have hgU : g ∈ U := by
    by_contra hnot; exact hg (by dsimp only [compactSmoothIndSingleFun]; rw [dite_eq_right hnot])
  exact Set.mem_iUnion₂.mpr ⟨1, Finset.mem_singleton_self 1, g, hgU, mul_one g⟩

/-- Extension by zero outside an open subgroup `U ≤ G`, defining a `U`-equivariant `k`-linear map
`ι_σ : σ → (compactSmoothInd U.toSubgroup σ)|_U` sending `w` to `g ↦ σ g w` on `U` and `0` outside
`U`. -/
noncomputable def compactSmoothIndSingle (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) :
    IntertwiningMap σ ((compactSmoothInd U.toSubgroup σ).comp U.toSubgroup.subtype) where
  toLinearMap :=
    { toFun w := ⟨compactSmoothIndSingleFun U σ w, compactSmoothIndSingleFun_mem U hσ w⟩
      map_add' w₁ w₂ := Subtype.ext (funext fun g ↦ by
        classical
        change compactSmoothIndSingleFun U σ (w₁ + w₂) g =
          compactSmoothIndSingleFun U σ w₁ g + compactSmoothIndSingleFun U σ w₂ g
        dsimp only [compactSmoothIndSingleFun]
        split_ifs with hg
        · exact map_add (σ ⟨g, hg⟩) w₁ w₂
        · exact (add_zero 0).symm)
      map_smul' c w := Subtype.ext (funext fun g ↦ by
        classical
        change compactSmoothIndSingleFun U σ (c • w) g = c • compactSmoothIndSingleFun U σ w g
        dsimp only [compactSmoothIndSingleFun]
        split_ifs with hg
        · exact map_smul (σ ⟨g, hg⟩) c w
        · exact (smul_zero c).symm) }
  isIntertwining' u₀ := by
    classical ext w g
    change compactSmoothIndSingleFun U σ (σ u₀ w) g = compactSmoothIndSingleFun U σ w (g * (u₀ : G))
    dsimp only [compactSmoothIndSingleFun]
    by_cases hg : g ∈ U
    · have hgu : g * (u₀ : G) ∈ U := U.mul_mem hg u₀.property
      rw [dite_eq_left hg, dite_eq_left hgu,
        show (⟨g * (u₀ : G), hgu⟩ : U.toSubgroup) = ⟨g, hg⟩ * u₀ from rfl,
        map_mul, mul_apply_eq_comp]
    · have hgu : g * (u₀ : G) ∉ U :=
        fun hm ↦ hg ((U.toSubgroup.mul_mem_cancel_right u₀.property).mp hm)
      rw [dite_eq_right hg, dite_eq_right hgu]

/-- Pointwise formula for extension by zero `compactSmoothIndSingle U hσ`. -/
theorem compactSmoothIndSingle_def (U : OpenSubgroup G) {σ : Representation k U.toSubgroup W}
    (hσ : σ.IsSmooth) (w : W) (g : G) [Decidable (g ∈ U)] :
    (compactSmoothIndSingle U hσ w : G → W) g = if hg : g ∈ U then σ ⟨g, hg⟩ w else 0 := by
  change compactSmoothIndSingleFun U σ w g = _; dsimp only [compactSmoothIndSingleFun]; congr

/-- On `g ∈ U`, `compactSmoothIndSingle U hσ w` evaluates to `σ ⟨g, hg⟩ w`. -/
theorem coe_compactSmoothIndSingle_apply_of_mem (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (w : W) {g : G} (hg : g ∈ U) :
    (compactSmoothIndSingle U hσ w : G → W) g = σ ⟨g, hg⟩ w := by
  classical rw [compactSmoothIndSingle_def, dite_eq_left hg]

/-- Outside `U`, `compactSmoothIndSingle U hσ w` vanishes. -/
theorem coe_compactSmoothIndSingle_apply_of_notMem (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (w : W) {g : G} (hg : g ∉ U) :
    (compactSmoothIndSingle U hσ w : G → W) g = 0 := by
  classical rw [compactSmoothIndSingle_def, dite_eq_right hg]

/-- Evaluating `compactSmoothIndSingle U hσ w` at `1 : G` recovers `w`. -/
@[simp, grind =]
theorem coe_compactSmoothIndSingle_apply_one (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (w : W) :
    (compactSmoothIndSingle U hσ w : G → W) 1 = w := by
  rw [coe_compactSmoothIndSingle_apply_of_mem U hσ w U.one_mem]
  exact congrFun (congrArg DFunLike.coe (map_one σ)) w

/-- Extension by zero `compactSmoothIndSingle U hσ` is injective. -/
theorem compactSmoothIndSingle_injective (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) :
    Function.Injective (compactSmoothIndSingle U hσ) := fun _ _ h ↦ by
  simpa only [coe_compactSmoothIndSingle_apply_one] using
    congrFun (congrArg (fun φ : compactSmoothIndSubmodule U.toSubgroup σ ↦ (φ : G → W)) h) 1

/-- Along any section `s : (U \ G) → G` of right cosets, an element `f` of
`compactSmoothIndSubmodule U.toSubgroup σ` vanishes at `s q` for all but finitely many `q`. -/
theorem finite_support_section_compactSmoothInd (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W}
    {s : Quotient (QuotientGroup.rightRel U.toSubgroup) → G}
    (hs : ∀ q, Quotient.mk (QuotientGroup.rightRel U.toSubgroup) (s q) = q)
    (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    {q : Quotient (QuotientGroup.rightRel U.toSubgroup) | (f : G → W) (s q) ≠ 0}.Finite :=
  (finite_image_rightCoset_support U f).subset fun q hq ↦ ⟨s q, hq, hs q⟩

private theorem hasFiniteSupport_sectionTerm (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth)
    {s : Quotient (QuotientGroup.rightRel U.toSubgroup) → G}
    (hs : ∀ q, Quotient.mk (QuotientGroup.rightRel U.toSubgroup) (s q) = q)
    (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    Function.HasFiniteSupport fun q ↦ compactSmoothInd U.toSubgroup σ (s q)⁻¹
      (compactSmoothIndSingle U hσ ((f : G → W) (s q))) :=
  (finite_support_section_compactSmoothInd U hs f).subset fun q hq hzero ↦ hq (by
    change compactSmoothInd U.toSubgroup σ (s q)⁻¹
      (compactSmoothIndSingle U hσ ((f : G → W) (s q))) = 0
    rw [hzero, map_zero, map_zero])

/-- Finite right-coset decomposition of `compactSmoothInd U.toSubgroup σ`: for any section
`s : (U \ G) → G` of right cosets and any `f : compactSmoothIndSubmodule U.toSubgroup σ`, `f` is
the finite sum of right-translated extension-by-zero vectors `(s q)⁻¹ • ι_σ (f (s q))`. -/
theorem compactSmoothInd_eq_finsum_section (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth)
    {s : Quotient (QuotientGroup.rightRel U.toSubgroup) → G}
    (hs : ∀ q, Quotient.mk (QuotientGroup.rightRel U.toSubgroup) (s q) = q)
    (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    f = ∑ᶠ q : Quotient (QuotientGroup.rightRel U.toSubgroup),
      compactSmoothInd U.toSubgroup σ (s q)⁻¹
        (compactSmoothIndSingle U hσ ((f : G → W) (s q))) := by
  let evalAt : G → (compactSmoothIndSubmodule U.toSubgroup σ →+ W) := fun g ↦
    { toFun φ := (φ : G → W) g, map_zero' := rfl, map_add' _ _ := rfl }
  apply Subtype.ext; funext g; change (f : G → W) g = evalAt g _
  rw [(evalAt g).map_finsum (hasFiniteSupport_sectionTerm U hσ hs f),
    finsum_eq_single _ (Quotient.mk (QuotientGroup.rightRel U.toSubgroup) g)]
  · let q₀ := Quotient.mk (QuotientGroup.rightRel U.toSubgroup) g
    have hrel : g * (s q₀)⁻¹ ∈ U := QuotientGroup.rightRel_apply.mp (Quotient.exact (hs q₀))
    change (f : G → W) g = (compactSmoothIndSingle U hσ ((f : G → W) (s q₀)) : G → W) (g * (s q₀)⁻¹)
    rw [coe_compactSmoothIndSingle_apply_of_mem U hσ _ hrel]
    simpa only [inv_mul_cancel_right] using
      compactSmoothIndSubmodule_apply_mul_left f ⟨g * (s q₀)⁻¹, hrel⟩ (s q₀)
  · intro q hqq₀
    exact coe_compactSmoothIndSingle_apply_of_notMem U hσ _ fun hm ↦
      hqq₀ ((hs q).symm.trans (Quotient.sound (QuotientGroup.rightRel_apply.mpr hm)))

private theorem hasFiniteSupport_frobeniusLeftSummand (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} {ρ : Representation k G V}
    (ψ : IntertwiningMap σ (ρ.comp U.toSubgroup.subtype))
    (f : compactSmoothIndSubmodule U.toSubgroup σ) :
    Function.HasFiniteSupport (frobeniusLeftSummand U ψ f) := by
  refine (finite_image_rightCoset_support U f).subset fun q hq ↦ ?_
  induction q using Quotient.inductionOn with | h g => ?_
  exact ⟨g, fun hfg ↦ hq (by rw [frobeniusLeftSummand_mk, hfg, map_zero, map_zero]), rfl⟩

/-- Left Frobenius Reciprocity for compact smooth induction from an open subgroup: for any smooth
representation `σ` of `U` and *every* (not necessarily smooth) `k`-linear representation `ρ` of
`G`, precomposition with `compactSmoothIndSingle U hσ` defines a `k`-linear isomorphism between
`G`-equivariant maps `compactSmoothInd U.toSubgroup σ → ρ` and `U`-equivariant maps `σ → ρ|_U`. -/
noncomputable def compactSmoothIndFrobeniusEquiv (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (ρ : Representation k G V) :
    IntertwiningMap (compactSmoothInd U.toSubgroup σ) ρ ≃ₗ[k]
      IntertwiningMap σ (ρ.comp U.toSubgroup.subtype) where
  toFun Ψ := (Ψ.res U.toSubgroup.subtype).comp (compactSmoothIndSingle U hσ)
  map_add' _ _ := by ext _; simp
  map_smul' _ _ := by ext _; simp
  invFun ψ :=
    { toLinearMap :=
        { toFun f := ∑ᶠ q, frobeniusLeftSummand U ψ f q
          map_add' f₁ f₂ := by
            have hadd : ∀ q, frobeniusLeftSummand U ψ (f₁ + f₂) q =
                frobeniusLeftSummand U ψ f₁ q + frobeniusLeftSummand U ψ f₂ q := fun q ↦ by
              induction q using Quotient.inductionOn with | h g => ?_
              simp only [frobeniusLeftSummand_mk]
              change ρ g⁻¹ (ψ ((f₁ : G → W) g + (f₂ : G → W) g)) = _; rw [map_add, map_add]
            simp_rw [hadd]
            exact finsum_add_distrib (hasFiniteSupport_frobeniusLeftSummand U ψ f₁)
              (hasFiniteSupport_frobeniusLeftSummand U ψ f₂)
          map_smul' c f := by
            have hsmul : ∀ q, frobeniusLeftSummand U ψ (c • f) q =
                c • frobeniusLeftSummand U ψ f q := fun q ↦ by
              induction q using Quotient.inductionOn with | h g => ?_
              simp only [frobeniusLeftSummand_mk]
              change ρ g⁻¹ (ψ (c • (f : G → W) g)) = _; rw [map_smul, map_smul]
            simp only [RingHom.id_apply]; simp_rw [hsmul]
            exact (smul_finsum' c (hasFiniteSupport_frobeniusLeftSummand U ψ f)).symm }
      isIntertwining' x := by
        ext f
        have hmap := (ρ x).toAddMonoidHom.map_finsum (hasFiniteSupport_frobeniusLeftSummand U ψ f)
        change (∑ᶠ q, frobeniusLeftSummand U ψ (compactSmoothInd U.toSubgroup σ x f) q) =
          ρ x (∑ᶠ q, frobeniusLeftSummand U ψ f q)
        rw [show ρ x (∑ᶠ q, frobeniusLeftSummand U ψ f q) =
          ∑ᶠ q, ρ x (frobeniusLeftSummand U ψ f q) from hmap]
        refine finsum_eq_of_bijective (rightCosetShift U.toSubgroup x)
          (rightCosetShift_bijective U.toSubgroup x) fun q ↦ ?_
        induction q using Quotient.inductionOn with | h g => ?_
        change ρ g⁻¹ (ψ ((f : G → W) (g * x))) = ρ x (ρ (g * x)⁻¹ (ψ ((f : G → W) (g * x))))
        rw [← mul_apply_eq_comp, ← map_mul]; congr 2; group }
  left_inv Ψ := IntertwiningMap.ext (LinearMap.ext fun f ↦ by
    change (∑ᶠ q, frobeniusLeftSummand U
      ((Ψ.res U.toSubgroup.subtype).comp (compactSmoothIndSingle U hσ)) f q) = Ψ f
    have hs : ∀ q, Quotient.mk (QuotientGroup.rightRel U.toSubgroup) (Quotient.out q) = q :=
      Quotient.out_eq
    conv_rhs => rw [compactSmoothInd_eq_finsum_section U hσ hs f]
    have hmap := Ψ.toLinearMap.toAddMonoidHom.map_finsum (hasFiniteSupport_sectionTerm U hσ hs f)
    rw [show Ψ (∑ᶠ q, compactSmoothInd U.toSubgroup σ (Quotient.out q)⁻¹
          (compactSmoothIndSingle U hσ ((f : G → W) (Quotient.out q)))) =
        ∑ᶠ q, Ψ (compactSmoothInd U.toSubgroup σ (Quotient.out q)⁻¹
          (compactSmoothIndSingle U hσ ((f : G → W) (Quotient.out q)))) from hmap]
    refine finsum_congr fun q ↦ ?_
    conv_lhs => rw [← hs q]
    rw [frobeniusLeftSummand_mk, IntertwiningMap.comp_apply, IntertwiningMap.coe_res]
    exact (IntertwiningMap.isIntertwining _ _ Ψ (Quotient.out q)⁻¹ _).symm)
  right_inv ψ := by
    apply IntertwiningMap.ext; apply LinearMap.ext; intro w
    change (((IntertwiningMap.res
      { toLinearMap := { toFun := fun f ↦ ∑ᶠ q, frobeniusLeftSummand U ψ f q,
                         map_add' := _, map_smul' := _ },
        isIntertwining' := _ } U.toSubgroup.subtype).comp
      (compactSmoothIndSingle U hσ)) : W → V) w = ψ w
    simp only [IntertwiningMap.comp_apply, IntertwiningMap.coe_res]
    change (∑ᶠ q, frobeniusLeftSummand U ψ (compactSmoothIndSingle U hσ w) q) = ψ w
    rw [finsum_eq_single _ (Quotient.mk (QuotientGroup.rightRel U.toSubgroup) 1)]
    · rw [frobeniusLeftSummand_mk, coe_compactSmoothIndSingle_apply_one,
        inv_one, map_one, one_apply_eq_self]
    · intro q hqq₁
      induction q using Quotient.inductionOn with | h g => ?_
      have hgU : g ∉ U := fun hm ↦ hqq₁ (Quotient.sound
        (QuotientGroup.rightRel_apply.mpr (by rw [one_mul]; exact U.inv_mem hm)))
      rw [frobeniusLeftSummand_mk, coe_compactSmoothIndSingle_apply_of_notMem U hσ w hgU,
        map_zero, map_zero]

/-- Unfolding `compactSmoothIndFrobeniusEquiv U hσ ρ Ψ` as precomposition with
`compactSmoothIndSingle U hσ`. -/
theorem compactSmoothIndFrobeniusEquiv_def (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (ρ : Representation k G V)
    (Ψ : IntertwiningMap (compactSmoothInd U.toSubgroup σ) ρ) :
    compactSmoothIndFrobeniusEquiv U hσ ρ Ψ =
      (Ψ.res U.toSubgroup.subtype).comp (compactSmoothIndSingle U hσ) := by rfl

/-- Pointwise evaluation of `compactSmoothIndFrobeniusEquiv U hσ ρ Ψ` on `w : W`. -/
@[simp, grind =]
theorem compactSmoothIndFrobeniusEquiv_apply (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (ρ : Representation k G V)
    (Ψ : IntertwiningMap (compactSmoothInd U.toSubgroup σ) ρ) (w : W) :
    compactSmoothIndFrobeniusEquiv U hσ ρ Ψ w = Ψ (compactSmoothIndSingle U hσ w) := by
  rw [compactSmoothIndFrobeniusEquiv_def, IntertwiningMap.comp_apply, IntertwiningMap.coe_res]

/-- Evaluating the inverse Frobenius map `(compactSmoothIndFrobeniusEquiv U hσ ρ).symm ψ` on an
extension-by-zero vector `compactSmoothIndSingle U hσ w` recovers `ψ w`. -/
@[simp]
theorem compactSmoothIndFrobeniusEquiv_symm_apply_single (U : OpenSubgroup G)
    {σ : Representation k U.toSubgroup W} (hσ : σ.IsSmooth) (ρ : Representation k G V)
    (ψ : IntertwiningMap σ (ρ.comp U.toSubgroup.subtype)) (w : W) :
    (compactSmoothIndFrobeniusEquiv U hσ ρ).symm ψ (compactSmoothIndSingle U hσ w) = ψ w := by
  have hw := DFunLike.congr_fun (LinearEquiv.apply_symm_apply
    (compactSmoothIndFrobeniusEquiv U hσ ρ) ψ) w
  rwa [compactSmoothIndFrobeniusEquiv_apply] at hw

end OpenSubgroupCompactInd

end Representation
