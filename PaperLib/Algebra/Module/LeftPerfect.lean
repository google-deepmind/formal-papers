module

public import PaperLib.RingTheory.FinitisticDimension.Perfect
public import PaperLib.RingTheory.Flat.PureInjective
public import TauCeti.RingTheory.Jacobson.TNilpotent

import TauCeti.Algebra.Category.ModuleCat.Projective.SequentialColimit
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Left T-Nilpotent Ideals and Noncommutative Bass's Theorem P

This module complements `TauCeti.RingTheory.Jacobson.TNilpotent` with additional closure and
bridge lemmas for left T-nilpotent ideals (`TauCeti.IsLeftTNilpotent`) over general (not
necessarily commutative) associative unital rings `R`, and proves the noncommutative Bass
Theorem P characterizing left perfect rings:

1. **Additional lemmas for left T-nilpotent ideals (`TauCeti.IsLeftTNilpotent`)**: containment in
   `Ring.jacobson R`, left T-nilpotence of `⊥`, preservation under `MonoidWithZeroHom` images and
   surjective ring homomorphisms, and equivalence with `Ideal.IsTNilpotent` over commutative rings.
2. **Noncommutative Bass's Theorem P (`Ring.isLeftPerfect_ring_tfae`)**: for any ring `R : Type u`,
   the following four conditions are equivalent:
   1. `R` is left perfect (`Ring.IsLeftPerfect R`);
   2. `R` satisfies DCC on principal right ideals (`Ring.HasDCCPrincipalRightIdeals R`);
   3. every left `R`-module in `Type u` satisfying `Module.IsFlat R M` is projective;
   4. `R ⧸ Ring.jacobson R` is a semisimple ring and
      `TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R)`.
3. **Structural corollaries and non-vacuity witnesses**: consequences of `Ring.IsLeftPerfect R`,
   universe-polymorphic projective covers (`Ring.IsLeftPerfect.exists_isProjectiveCover_univ`),
   existence of maximal submodules for nontrivial projective modules, and concrete witnesses that
   `Matrix (Fin 2) (Fin 2) ℚ` is left perfect (and noncommutative) whereas `ℤ` fails DCC on
   principal right ideals.

## Main declarations

- `TauCeti.IsLeftTNilpotent.le_jacobson`, `TauCeti.isLeftTNilpotent_bot`,
  `TauCeti.IsLeftTNilpotent.image`, `TauCeti.IsLeftTNilpotent.map`,
  `Ideal.isLeftTNilpotent_iff_isTNilpotent`
- `Ring.HasDCCPrincipalRightIdeals`, `Ring.hasDCCPrincipalRightIdeals_def`,
  `Ring.hasDCCPrincipalRightIdeals_iff`, `Ring.isLeftPerfect_ring_tfae`
- `Ring.IsLeftPerfect.isSemisimpleRing_quotient_jacobson`,
  `Ring.IsLeftPerfect.isLeftTNilpotent_jacobson`, `Ring.IsLeftPerfect.hasDCCPrincipalRightIdeals`,
  `Ring.IsLeftPerfect.projective_of_isFlat`, `Ring.IsLeftPerfect.exists_isProjectiveCover_univ`,
  `Ring.IsLeftPerfect.exists_coatom_of_projective`
- `Ring.isLeftPerfect_matrix_two_rat`, `Ring.not_hasDCCPrincipalRightIdeals_int`

## References

* Hossein Faridian, *A Note on Projective Modules*, arXiv:2011.08086 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DirectSum

/-! ### 1. Additional lemmas for left T-nilpotent ideals -/

namespace TauCeti

/-- Every left T-nilpotent ideal is contained in the Jacobson radical `Ring.jacobson R`. -/
theorem IsLeftTNilpotent.le_jacobson {R : Type*} [Ring R] {I : Ideal R}
    (hI : IsLeftTNilpotent (I : Set R)) : I ≤ Ring.jacobson R := fun _ hx ↦
  TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
    hI.isNilpotent (I.mul_mem_left y hx)

/-- The zero ideal is left T-nilpotent. -/
theorem isLeftTNilpotent_bot {R : Type*} [Semiring R] :
    IsLeftTNilpotent ((⊥ : Ideal R) : Set R) :=
  IsLeftTNilpotent.of_isNilpotent ⟨1, by simp⟩

/-- Left T-nilpotence is preserved under images along `MonoidWithZeroHom`. -/
theorem IsLeftTNilpotent.image {A B : Type*} [MonoidWithZero A] [MonoidWithZero B]
    {f : A →*₀ B} {S : Set A} (hS : IsLeftTNilpotent S) :
    IsLeftTNilpotent (f '' S) := isLeftTNilpotent_iff.mpr fun b hb ↦ by
  choose a ha hfa using hb
  obtain ⟨n, hn⟩ := isLeftTNilpotent_iff.mp hS a ha
  refine ⟨n, ?_⟩
  have hcomp : b = f ∘ a := funext fun i ↦ (hfa i).symm
  rw [hcomp, ← List.map_map, ← map_list_prod f, hn, map_zero]

/-- Left T-nilpotence of ideals is preserved under surjective ring homomorphisms. -/
theorem IsLeftTNilpotent.map {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Surjective f) {I : Ideal R} (hI : IsLeftTNilpotent (I : Set R)) :
    IsLeftTNilpotent ((I.map f : Ideal S) : Set S) := by
  have hEq : ((I.map f : Ideal S) : Set S) = (f : R →*₀ S) '' (I : Set R) := by
    ext y
    simpa [Set.mem_image] using Ideal.mem_map_iff_of_surjective f hf
  rw [hEq]
  exact hI.image

end TauCeti

namespace Ideal

/-- Over a commutative ring, left T-nilpotence coincides with `Ideal.IsTNilpotent`. -/
theorem isLeftTNilpotent_iff_isTNilpotent {R : Type*} [CommRing R] (I : Ideal R) :
    TauCeti.IsLeftTNilpotent (I : Set R) ↔ I.IsTNilpotent := by
  have hprod (a : ℕ → R) (n : ℕ) :
      (List.map a (List.range n)).prod = (Finset.range n).prod a := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]
  simp only [TauCeti.isLeftTNilpotent_iff, SetLike.mem_coe, Ideal.isTNilpotent_iff, hprod]

end Ideal

/-! ### 2. Noncommutative Bass's Theorem P -/

namespace Ring

section BassTheoremP

universe u v

/-- A ring `R` has **DCC on principal right ideals** if every descending chain
`a 0 * R ⊇ a 1 * R ⊇ ...` of principal right ideals (`a (n + 1) = a n * c n`) stabilizes at
some index `N` (`a N = a (N + 1) * d`). -/
def HasDCCPrincipalRightIdeals (R : Type u) [Ring R] : Prop :=
  ∀ a : ℕ → R, (∀ n, ∃ c : R, a (n + 1) = a n * c) → ∃ N : ℕ, ∃ d : R, a N = a (N + 1) * d

/-- Definitional expansion of `Ring.HasDCCPrincipalRightIdeals`. -/
theorem hasDCCPrincipalRightIdeals_def (R : Type u) [Ring R] :
    HasDCCPrincipalRightIdeals R = (∀ a : ℕ → R, (∀ n, ∃ c : R, a (n + 1) = a n * c) →
      ∃ N : ℕ, ∃ d : R, a N = a (N + 1) * d) := rfl

/-- Logical equivalence characterization of `Ring.HasDCCPrincipalRightIdeals`. -/
@[grind =]
theorem hasDCCPrincipalRightIdeals_iff (R : Type u) [Ring R] :
    HasDCCPrincipalRightIdeals R ↔ ∀ a : ℕ → R, (∀ n, ∃ c : R, a (n + 1) = a n * c) →
      ∃ N : ℕ, ∃ d : R, a N = a (N + 1) * d := Iff.rfl

private lemma projective_of_isFlat_of_isProjectiveCover {R : Type u} [Ring R]
    {P M : Type u} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    (hM : Module.IsFlat R M) {f : P →ₗ[R] M} (hf : TauCeti.IsProjectiveCover f) :
    Module.Projective R M := by
  have hprojP : Module.Projective R P := hf.projective
  have hker_bot : LinearMap.ker f = ⊥ := eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr <| by
    by_contra hx0
    obtain ⟨s, hs⟩ := Module.projective_def.mp hf.projective
    classical
    let S : Finset P := (s x).support
    let incl : (S →₀ R) →ₗ[R] P := Finsupp.linearCombination R fun q : S ↦ q.val
    let sx_S : S →₀ R := ∑ q ∈ S.attach, Finsupp.single q (s x q.val)
    have hincl_sx : incl sx_S = x := by
      simp only [incl, sx_S, map_sum, Finsupp.linearCombination_single]
      rw [Finset.sum_attach S (fun p ↦ s x p • p)]
      simpa [S, Finsupp.linearCombination_apply, Finsupp.sum] using hs x
    let K : Submodule R (S →₀ R) := Submodule.span R {sx_S}
    have hKle : K ≤ LinearMap.ker (f ∘ₗ incl) := (Submodule.span_singleton_le_iff_mem sx_S _).mpr
      (by rw [LinearMap.mem_ker, LinearMap.comp_apply, hincl_sx, hx])
    have : Module.FinitePresentation R ((S →₀ R) ⧸ K) := Module.finitePresentation_of_surjective
      K.mkQ K.mkQ_surjective (by simpa [K.ker_mkQ] using Submodule.fg_span_singleton sx_S)
    obtain ⟨k, g, y, hy⟩ := (Module.isFlat_iff R M).mp hM (K.liftQ (f ∘ₗ incl) hKle)
    let a : (S →₀ R) →ₗ[R] (Fin k →₀ R) := g.comp K.mkQ
    have hya : f ∘ₗ incl = y ∘ₗ a := by rw [← K.liftQ_mkQ (f ∘ₗ incl) hKle, hy]; rfl
    have has : a sx_S = 0 := by
      dsimp only [a, LinearMap.comp_apply]
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr
        (Submodule.mem_span_singleton_self sx_S), map_zero]
    obtain ⟨u, hfu⟩ := Module.projective_lifting_property f y hf.surjective
    let ψ : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R fun q : P ↦
      if hq : q ∈ S then u (a (Finsupp.single ⟨q, hq⟩ 1)) else q
    have hfψ : f ∘ₗ ψ = f ∘ₗ Finsupp.linearCombination R id := by
      ext q; simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ψ,
        Finsupp.linearCombination_single, one_smul, id_eq]
      split_ifs with hq
      · calc f (u (a (Finsupp.single ⟨q, hq⟩ 1))) = y (a (Finsupp.single ⟨q, hq⟩ 1)) :=
            LinearMap.congr_fun hfu _
          _ = (f ∘ₗ incl) (Finsupp.single ⟨q, hq⟩ 1) := LinearMap.congr_fun hya.symm _
          _ = f q := by rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]
      · rfl
    have hfφ : f ∘ₗ (ψ ∘ₗ s) = f := LinearMap.ext fun p ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        show f (ψ (s p)) = f (Finsupp.linearCombination R id (s p)) from
          LinearMap.congr_fun hfψ (s p), hs p]
    have hφx : (ψ ∘ₗ s) x = 0 := by
      change ψ (s x) = 0; rw [← (s x).sum_single, Finsupp.sum, map_sum]
      calc ∑ q ∈ S, ψ (Finsupp.single q (s x q))
          = ∑ q ∈ S.attach, s x q.val • u (a (Finsupp.single q 1)) := by
            rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun q _ ↦ by simp [ψ, q.property]
        _ = u (a sx_S) := by
            simp only [sx_S, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        _ = 0 := by rw [has, map_zero]
    exact hx0 ((hf.bijective_of_comp_eq hf hfφ).1 (hφx.trans (map_zero _).symm))
  exact Module.Projective.of_equiv'
    (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker_bot, hf.surjective⟩)

private lemma exists_stage_of_colimit {R : Type u} [Ring R] (F : ℕ ⥤ ModuleCat.{u} R)
    (m : (Limits.colimit F : ModuleCat.{u} R)) :
    ∃ (k : ℕ) (x : F.obj k), (Limits.colimit.ι F k).hom x = m := by
  have hmono : Monotone fun k : ℕ ↦ LinearMap.range (Limits.colimit.ι F k).hom := by
    intro i j hij _ ⟨x, hx⟩
    exact ⟨(F.map (homOfLE hij)).hom x, by
      rw [← hx]; exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (Limits.colimit.w F (homOfLE hij))) x⟩
  have htop := TauCeti.ModuleCat.iSup_range_eq_top_of_isColimit (Limits.colimit.isColimit F)
  obtain ⟨k, x, hx⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp
    (htop ▸ Submodule.mem_top (x := m))
  exact ⟨k, x, hx⟩

private lemma exists_map_eq_zero_of_colimit_eq_zero {R : Type u} [Ring R]
    (F : ℕ ⥤ ModuleCat.{u} R) {k : ℕ} {x : F.obj k}
    (hx : (Limits.colimit.ι F k).hom x = 0) :
    ∃ m : ℕ, ∃ hkm : k ≤ m, (F.map (homOfLE hkm)).hom x = 0 := by
  let S := ModuleCat.telescopeShortComplex F (Limits.colimit.cocone F)
  have hS : S.ShortExact :=
    ModuleCat.shortExact_telescopeShortComplex F (Limits.colimit.isColimit F)
  let e₁ := eqToIso (ModuleCat.telescopeShortComplex_X₁ F (Limits.colimit.cocone F))
  let e₂ := eqToIso (ModuleCat.telescopeShortComplex_X₂ F (Limits.colimit.cocone F))
  let e₃ := eqToIso (ModuleCat.telescopeShortComplex_X₃ F (Limits.colimit.cocone F))
  have hSf_eq : S.f = e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv :=
    ModuleCat.telescopeShortComplex_f F (Limits.colimit.cocone F)
  have hSg_eq : S.g = e₂.hom ≫ ConcreteCategory.ofHom (C := ModuleCat R)
      (X := ModuleCat.of R (⨁ n, F.obj n)) (Y := (Limits.colimit.cocone F).pt)
      (DirectSum.toModule R ℕ (Limits.colimit.cocone F).pt
        fun n ↦ ((Limits.colimit.cocone F).ι.app n).hom) ≫ e₃.inv :=
    ModuleCat.telescopeShortComplex_g F (Limits.colimit.cocone F)
  have hzero : S.g.hom (e₂.inv.hom (DirectSum.lof R ℕ (fun n ↦ F.obj n) k x)) = 0 := by
    have hcomp : e₂.inv ≫ S.g = ConcreteCategory.ofHom (C := ModuleCat R)
        (X := ModuleCat.of R (⨁ n, F.obj n)) (Y := (Limits.colimit.cocone F).pt)
        (DirectSum.toModule R ℕ (Limits.colimit.cocone F).pt
          fun n ↦ ((Limits.colimit.cocone F).ι.app n).hom) ≫ e₃.inv := by
      rw [hSg_eq, Iso.inv_hom_id_assoc]
    have hap := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp)
      (DirectSum.lof R ℕ (fun n ↦ F.obj n) k x)
    change S.g.hom (e₂.inv.hom _) = e₃.inv.hom (DirectSum.toModule R ℕ _ _ _) at hap
    rw [hap, DirectSum.toModule_lof]; exact (congrArg e₃.inv.hom hx).trans (map_zero _)
  obtain ⟨y, hy⟩ :=
    (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact) _).mp hzero
  have hf : e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) = S.f ≫ e₂.hom := by
    rw [hSf_eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let a : ⨁ n, F.obj n := e₁.hom.hom y
  have ha : ModuleCat.telescopeDiff F a = DirectSum.lof R ℕ (fun n ↦ F.obj n) k x := by
    simpa [a] using (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) y).trans
      (congrArg e₂.hom.hom hy)
  have hlt (m : ℕ) (hm : m < k) : a m = 0 := by
    induction m with
    | zero => simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm.ne] using congr($ha 0)
    | succ m ih =>
      simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm.ne, ih (by omega)] using
        congr($ha (m + 1))
  have hk : a k = x := by
    rcases k with _ | k
    · simpa [DirectSum.lof_eq_of] using congr($ha 0)
    · simpa [DirectSum.lof_eq_of, hlt k (by omega)] using congr($ha (k + 1))
  have hsucc (m : ℕ) (hm : k ≤ m) :
      a (m + 1) = (F.map (homOfLE (m.le_add_right 1))).hom (a m) := by
    have h := congr($ha (m + 1))
    simp only [ModuleCat.telescopeDiff_apply_succ, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ (by omega : m + 1 ≠ k)] at h
    exact sub_eq_zero.1 h
  have hiter (d : ℕ) : a (k + d) = (F.map (homOfLE (Nat.le_add_right k d))).hom x := by
    induction d with
    | zero =>
      calc a (k + 0) = x := hk
        _ = (F.map (𝟙 k)).hom x := by simp
        _ = (F.map (homOfLE (Nat.le_add_right k 0))).hom x := by rw [Subsingleton.elim (𝟙 k)]
    | succ d ih =>
      have hcomp : homOfLE (Nat.le_add_right k d) ≫ homOfLE ((k + d).le_add_right 1) =
          homOfLE (Nat.le_add_right k (d + 1)) := Subsingleton.elim _ _
      calc a (k + (d + 1)) = (F.map (homOfLE ((k + d).le_add_right 1))).hom (a (k + d)) :=
            hsucc (k + d) (Nat.le_add_right k d)
        _ = (F.map (homOfLE (Nat.le_add_right k d) ≫
              homOfLE ((k + d).le_add_right 1))).hom x := by
            rw [ih, F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
        _ = (F.map (homOfLE (Nat.le_add_right k (d + 1)))).hom x := by rw [hcomp]
  classical
  let d : ℕ := a.support.sup id + 1
  refine ⟨k + d, Nat.le_add_right k d, ?_⟩
  rw [← hiter d]
  exact DFinsupp.notMem_support_iff.mp fun hmem ↦
    by have hle : k + d ≤ a.support.sup id := Finset.le_sup (f := id) hmem; omega

private lemma isFlat_colimit_of_sequence {R : Type u} [Ring R] (c : ℕ → R) :
    let F : ℕ ⥤ ModuleCat.{u} R :=
      CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.mulRight R (c n)))
    Module.IsFlat R (Limits.colimit F : ModuleCat.{u} R) := by
  intro F P _ _ _ φ
  obtain ⟨n, m, p, q, hp, hpq⟩ := Module.FinitePresentation.exists_fin' R P
  have hker_eq : LinearMap.range q = LinearMap.ker p := (LinearMap.exact_iff.mp hpq).symm
  choose k x hx using fun i : Fin n ↦ exists_stage_of_colimit F (φ (p (Pi.single i 1)))
  let N₁ : ℕ := Finset.univ.sup k
  let y (i : Fin n) : F.obj N₁ :=
    (F.map (homOfLE (Finset.le_sup (Finset.mem_univ i)))).hom (x i)
  let g₁ : (Fin n → R) →ₗ[R] F.obj N₁ :=
    { toFun := fun v ↦ ∑ i : Fin n, v i • y i
      map_add' := fun v w ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Finset.mul_sum, mul_assoc] }
  have hdecomp {l : ℕ} (v : Fin l → R) : v = ∑ i : Fin l, v i • Pi.single i (1 : R) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hg₁ : (Limits.colimit.ι F N₁).hom ∘ₗ g₁ = φ ∘ₗ p := LinearMap.ext fun v ↦ by
    conv_rhs => rw [hdecomp v]
    change (Limits.colimit.ι F N₁).hom (∑ i : Fin n, v i • y i) = _
    simp only [LinearMap.comp_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (v i • ·) <|
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Limits.colimit.w F
        (homOfLE (Finset.le_sup (f := k) (Finset.mem_univ i))))) (x i)).trans (hx i)
  have hrel (j : Fin m) : ∃ (N' : ℕ) (hN' : N₁ ≤ N'),
      (F.map (homOfLE hN')).hom (g₁ (q (Pi.single j 1))) = 0 := by
    apply exists_map_eq_zero_of_colimit_eq_zero F
    have hq_ker : q (Pi.single j 1) ∈ LinearMap.ker p := hker_eq ▸ LinearMap.mem_range_self _ _
    have hcomp := LinearMap.congr_fun hg₁ (q (Pi.single j 1))
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp hq_ker, map_zero] at hcomp
  choose N' hN' hrel_zero using hrel
  let N : ℕ := max N₁ (Finset.univ.sup N')
  have hN₁N : N₁ ≤ N := le_max_left _ _
  let g₂ : (Fin n → R) →ₗ[R] F.obj N := (F.map (homOfLE hN₁N)).hom ∘ₗ g₁
  have hker_le : LinearMap.ker p ≤ LinearMap.ker g₂ := fun v hv ↦ by
    rw [← hker_eq, LinearMap.mem_range] at hv; obtain ⟨w, rfl⟩ := hv
    rw [LinearMap.mem_ker, hdecomp w, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul, map_smul]
    have hcomp : homOfLE hN₁N = homOfLE (hN' j) ≫
        homOfLE ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right N₁ _)) :=
      Subsingleton.elim _ _
    have hzero : g₂ (q (Pi.single j 1)) = 0 := by
      dsimp only [g₂, LinearMap.comp_apply]
      rw [hcomp, F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hrel_zero j, map_zero]
    rw [hzero, smul_zero]
  let ψ : P →ₗ[R] F.obj N := p.liftOfSurjective hp ⟨g₂, hker_le⟩
  have hψp : ψ ∘ₗ p = g₂ := congrArg Subtype.val ((p.liftOfSurjective hp).left_inv ⟨g₂, hker_le⟩)
  have hlift : (Limits.colimit.ι F N).hom ∘ₗ ψ = φ := LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := hp x
    calc (Limits.colimit.ι F N).hom (ψ (p v)) = (Limits.colimit.ι F N).hom (g₂ v) := by
          rw [← LinearMap.comp_apply ψ p, hψp]
      _ = (Limits.colimit.ι F N₁).hom (g₁ v) := LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (Limits.colimit.w F (homOfLE hN₁N))) (g₁ v)
      _ = φ (p v) := LinearMap.congr_fun hg₁ v
  refine ⟨1, (Finsupp.lsingle (0 : Fin 1) : R →ₗ[R] (Fin 1 →₀ R)) ∘ₗ
    (LinearMap.id : F.obj N →ₗ[R] R) ∘ₗ ψ,
    (Limits.colimit.ι F N).hom ∘ₗ (LinearMap.id : R →ₗ[R] F.obj N) ∘ₗ
      (FunLike.evalLinearMap R (Fin 1 →₀ R) (0 : Fin 1)), LinearMap.ext fun x ↦ ?_⟩
  change φ x = (Limits.colimit.ι F N).hom (Finsupp.single 0 (ψ x) 0)
  rw [Finsupp.single_eq_same, ← LinearMap.comp_apply _ ψ x, hlift]

private lemma dcc_right_of_colimit_projective {R : Type u} [Ring R]
    (h : ∀ c : ℕ → R,
      let F : ℕ ⥤ ModuleCat.{u} R :=
        CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.mulRight R (c n)))
      Module.Projective R (Limits.colimit F : ModuleCat.{u} R)) :
    HasDCCPrincipalRightIdeals R := fun a ha ↦ by
  choose c hc using ha
  let F : ℕ ⥤ ModuleCat.{u} R :=
    CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.mulRight R (c n)))
  let S := ModuleCat.telescopeShortComplex F (Limits.colimit.cocone F)
  have hS := ModuleCat.shortExact_telescopeShortComplex F (Limits.colimit.isColimit F)
  have hproj_colim := h c
  have hproj_pt : Module.Projective R (Limits.colimit.cocone F).pt :=
    Module.Projective.of_equiv'
      (Limits.colimit.isoColimitCocone ⟨_, Limits.colimit.isColimit F⟩).toLinearEquiv
  let e₁ := eqToIso (ModuleCat.telescopeShortComplex_X₁ F (Limits.colimit.cocone F))
  let e₂ := eqToIso (ModuleCat.telescopeShortComplex_X₂ F (Limits.colimit.cocone F))
  let e₃ := eqToIso (ModuleCat.telescopeShortComplex_X₃ F (Limits.colimit.cocone F))
  have hg_surj : Function.Surjective (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) :=
    (ConcreteCategory.bijective_of_isIso e₃.hom).2.comp
      (((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g).comp
        (ConcreteCategory.bijective_of_isIso e₂.inv).2)
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property
    (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) LinearMap.id hg_surj
  let σ : (DirectSum ℕ fun k ↦ F.obj k) →ₗ[R] (DirectSum ℕ fun k ↦ F.obj k) :=
    σ₀ ∘ₗ (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom)
  have hσ_idem : (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) ∘ₗ σ =
      e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom := by
    dsimp [σ]; rw [← LinearMap.comp_assoc, hσ₀, LinearMap.id_comp]
  let oneF (k : ℕ) : F.obj k := (1 : R)
  let e_n (n : ℕ) : DirectSum ℕ (fun k ↦ F.obj k) :=
    DirectSum.lof R ℕ (fun k ↦ F.obj k) n (oneF n)
  have hSf_eq : S.f = e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv :=
    ModuleCat.telescopeShortComplex_f F (Limits.colimit.cocone F)
  have hdg_df (x : DirectSum ℕ fun k ↦ F.obj k) :
      S.g.hom (e₂.inv.hom (ModuleCat.telescopeDiff F x)) = 0 := by
    have hf : ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv = e₁.inv ≫ S.f := by
      rw [hSf_eq, Iso.inv_hom_id_assoc]
    have hcomp : ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv ≫ S.g = 0 := by
      rw [← Category.assoc, hf, Category.assoc, S.zero, Limits.comp_zero]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) x
  have hpre (n : ℕ) : ∃ v : DirectSum ℕ (fun k ↦ F.obj k),
      ModuleCat.telescopeDiff F v = e_n n - σ (e_n n) := by
    have hzero : S.g.hom (e₂.inv.hom (e_n n - σ (e_n n))) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso e₃.hom).1
      rw [map_zero]; change (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) (e_n n - σ (e_n n)) = 0
      rw [map_sub, sub_eq_zero]; exact (LinearMap.congr_fun hσ_idem (e_n n)).symm
    obtain ⟨y, hy⟩ :=
      (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact) _).mp hzero
    refine ⟨e₁.hom.hom y, ?_⟩
    have hf : e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) = S.f ≫ e₂.hom := by
      rw [hSf_eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa using (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) y).trans
      (congrArg e₂.hom.hom hy)
  choose v hv using hpre
  let p (n : ℕ) : R := (List.map c (List.range n)).prod
  have hp_succ (n : ℕ) : p (n + 1) = p n * c n := by simp [p, List.range_succ]
  have hprod_a (n : ℕ) : a n = a 0 * p n := by
    induction n with | zero => simp [p] | succ n ih => rw [hc n, ih, hp_succ, mul_assoc]
  have hSf_en (n : ℕ) : ModuleCat.telescopeDiff F (e_n n) = e_n n - c n • e_n (n + 1) := by
    change ModuleCat.telescopeDiff F (DirectSum.lof R ℕ (fun k ↦ F.obj k) n (oneF n)) = _
    rw [ModuleCat.telescopeDiff_lof,
      show (F.map (homOfLE (n.le_add_right 1))).hom (oneF n) = c n • oneF (n + 1) by
        rw [CategoryTheory.Functor.ofSequence_map_homOfLE_succ]
        change (1 : R) * c n = c n * (1 : R); rw [one_mul, mul_one], map_smul]
  have hSg_prod (n : ℕ) : S.g.hom (e₂.inv.hom (e_n 0)) =
      p n • S.g.hom (e₂.inv.hom (e_n n)) := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      have h0 := hdg_df (e_n n)
      rw [hSf_en, map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at h0
      rw [ih, h0, smul_smul, hp_succ]
  have htele (n : ℕ) :
      ModuleCat.telescopeDiff F (∑ k ∈ Finset.range n, p k • e_n k) =
        e_n 0 - p n • e_n n := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, map_smul, hSf_en, smul_sub, smul_smul,
        hp_succ]; abel
  have hEq (n : ℕ) : v 0 - p n • v n = ∑ k ∈ Finset.range n, p k • e_n k := by
    apply ModuleCat.telescopeDiff_injective F
    rw [map_sub, map_smul, hv 0, hv n, htele n, smul_sub,
      show p n • σ (e_n n) = σ (e_n 0) by
        dsimp only [σ, LinearMap.comp_apply]; rw [← map_smul, ← map_smul, ← hSg_prod n]]; abel
  classical
  let N : ℕ := (v 0).support.sup id + 1
  have hv0N : (v 0 : DirectSum ℕ (fun k ↦ F.obj k)) N = 0 :=
    DFinsupp.notMem_support_iff.mp fun hmem ↦
      by have hle : N ≤ (v 0).support.sup id := Finset.le_sup (f := id) hmem; omega
  let evalN : (DirectSum ℕ fun k ↦ F.obj k) →ₗ[R] R :=
    (LinearMap.id : F.obj N →ₗ[R] R) ∘ₗ DirectSum.component R ℕ _ N
  have hcoord := congrArg evalN (hEq (N + 1))
  have hlhs : evalN (v 0 - p (N + 1) • v (N + 1)) = -(p (N + 1) * evalN (v (N + 1))) := by
    rw [map_sub, map_smul, smul_eq_mul, show evalN (v 0) = 0 from hv0N, zero_sub]
  have hrhs : evalN (∑ k ∈ Finset.range (N + 1), p k • e_n k) = p N := by
    rw [map_sum, Finset.sum_eq_single N]
    · rw [map_smul, smul_eq_mul, show evalN (e_n N) = 1 by
        change (DirectSum.lof R ℕ (fun k ↦ ↑(F.obj k)) N (oneF N)) N = (1 : R)
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same], mul_one]
    · intro k _ hkN
      rw [map_smul, smul_eq_mul, show evalN (e_n k) = 0 by
        change (DirectSum.lof R ℕ (fun k ↦ ↑(F.obj k)) k (oneF k)) N = (0 : R)
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hkN.symm], mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hmem
  rw [hlhs, hrhs] at hcoord; refine ⟨N, -(evalN (v (N + 1))), ?_⟩
  rw [hprod_a N, hprod_a (N + 1), ← hcoord, mul_neg, mul_neg, mul_assoc]

private lemma hasDCCPrincipalRightIdeals_of_surjective {R : Type u} {S : Type v}
    [Ring R] [Ring S] {f : R →+* S} (hf : Function.Surjective f)
    (hdcc : HasDCCPrincipalRightIdeals R) : HasDCCPrincipalRightIdeals S := fun b hb ↦ by
  choose c hc using hb; obtain ⟨b₀, hb₀⟩ := hf (b 0); choose cl hcl using fun n ↦ hf (c n)
  let a : ℕ → R := fun n ↦ b₀ * (List.map cl (List.range n)).prod
  have ha_map (n : ℕ) : f (a n) = b n := by
    induction n with
    | zero => simpa [a] using hb₀
    | succ n ih =>
      rw [hc n, ← ih]
      simp only [a, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ← mul_assoc, map_mul, hcl]
  obtain ⟨N, d, hN⟩ := hdcc a fun n ↦ ⟨cl n, by
    simp only [a, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, mul_assoc]⟩
  refine ⟨N, f d, ?_⟩
  have hfN : f (a N) = f (a (N + 1) * d) := congrArg f hN
  rwa [ha_map N, map_mul, ha_map (N + 1)] at hfN

private lemma exists_atom_le_of_dcc_left {B : Type u} [Ring B]
    (hdcc : ∀ b : ℕ → B, (∀ n, ∃ c : B, b (n + 1) = c * b n) →
      ∃ N : ℕ, ∃ d : B, b N = d * b (N + 1))
    {I : Ideal B} (hI : I ≠ ⊥) : ∃ m ≤ I, IsAtom m := by
  by_contra hno; push Not at hno
  obtain ⟨x₀, hx₀I, hx₀⟩ := (Submodule.ne_bot_iff I).mp hI
  have hstep : ∀ y ∈ I, y ≠ 0 →
      ∃ z ∈ I, z ≠ 0 ∧ (∃ c : B, z = c * y) ∧ ¬ ∃ d : B, y = d * z := by
    intro y hyI hy0
    have hnot_atom : ¬ IsAtom (Ideal.span ({y} : Set B)) :=
      fun hatom ↦ hno _ ((Ideal.span_singleton_le_iff_mem I).mpr hyI) hatom
    have hne_bot : (Ideal.span ({y} : Set B) : Ideal B) ≠ ⊥ := fun hbot ↦
      hy0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self y))
    have hK : ∃ K : Ideal B, K ≠ ⊥ ∧ K < Ideal.span {y} := by
      by_contra hnone; push Not at hnone
      exact hnot_atom ⟨hne_bot, fun K hKlt ↦ by_contra fun hKne ↦ hnone K hKne hKlt⟩
    obtain ⟨K, hKne, hKlt⟩ := hK
    obtain ⟨z, hzK, hz0⟩ := (Submodule.ne_bot_iff K).mp hKne
    have hz_span : z ∈ (Ideal.span ({y} : Set B) : Ideal B) := hKlt.le hzK
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz_span
    refine ⟨z, (Ideal.span_singleton_le_iff_mem I).mpr hyI hz_span, hz0, ⟨c, hc.symm⟩, ?_⟩
    rintro ⟨d, rfl⟩
    exact hKlt.not_ge ((Ideal.span_singleton_le_iff_mem K).mpr (K.mul_mem_left d hzK))
  let seq : ℕ → {y : B // y ∈ I ∧ y ≠ 0} :=
    Nat.rec ⟨x₀, hx₀I, hx₀⟩ fun _ p ↦
      let h := hstep p.val p.property.1 p.property.2; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  obtain ⟨N, d, hd⟩ := hdcc (fun n ↦ (seq n).val) fun n ↦
    (hstep (seq n).val (seq n).property.1 (seq n).property.2).choose_spec.2.2.1
  exact (hstep (seq N).val (seq N).property.1 (seq N).property.2).choose_spec.2.2.2 ⟨d, hd⟩

private lemma brauer_idempotent_of_isAtom {B : Type u} [Ring B]
    (hJ : Ring.jacobson B = ⊥) {m : Ideal B} (hm : IsAtom m) :
    ∃ e : B, IsIdempotentElem e ∧ e ≠ 0 ∧ Ideal.span {e} = m := by
  have hmul : ∃ y ∈ m, ∃ a ∈ m, y * a ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hm_le : m ≤ Ring.jacobson B := fun x hx ↦
      TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun r ↦ ⟨2, by
        rw [pow_two]; exact hzero (r * x) (m.mul_mem_left r hx) (r * x) (m.mul_mem_left r hx)⟩
    rw [hJ, le_bot_iff] at hm_le; exact hm.1 hm_le
  obtain ⟨y, hy, a, ha, hya⟩ := hmul
  let K : Ideal B := Submodule.map (LinearMap.mulRight B a) m
  have hKm : K ≤ m := fun _ hzx ↦ by
    obtain ⟨z, _, rfl⟩ := Submodule.mem_map.mp hzx; exact m.mul_mem_left z ha
  have hKne : K ≠ ⊥ := fun hbot ↦ hya <| by
    have hyK : (LinearMap.mulRight B a) y ∈ K := Submodule.mem_map_of_mem hy
    rw [hbot, Submodule.mem_bot] at hyK; exact hyK
  have hKeq : K = m := (hm.le_iff_eq hKne).mp hKm
  obtain ⟨e, he, hea⟩ := Submodule.mem_map.mp (hKeq.symm ▸ ha)
  change e * a = a at hea
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, mul_zero] at hya; exact hya rfl
  let L : Ideal B := m ⊓ LinearMap.ker (LinearMap.mulRight B a)
  have hLlt : L < m := lt_of_le_of_ne inf_le_left fun heq ↦ ha0 <|
    hea.symm.trans (LinearMap.mem_ker.mp (heq ▸ he : e ∈ L).2)
  have hLbot : L = ⊥ := hm.2 L hLlt
  have he_idem : IsIdempotentElem e := by
    have hdiff : e * e - e ∈ L := ⟨sub_mem (m.mul_mem_left e he) he,
      show (e * e - e) * a = 0 by rw [sub_mul, mul_assoc, hea, hea, sub_self]⟩
    rw [hLbot, Ideal.mem_bot, sub_eq_zero] at hdiff; exact hdiff
  have he0 : e ≠ 0 := fun h ↦ ha0 (by rw [h, zero_mul] at hea; exact hea.symm)
  have hspan_ne : (Ideal.span ({e} : Set B) : Ideal B) ≠ ⊥ := fun hbot ↦
    he0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self e))
  exact ⟨e, he_idem, he0, (hm.le_iff_eq hspan_ne).mp ((Ideal.span_singleton_le_iff_mem m).mpr he)⟩

private lemma isSemisimpleRing_of_dcc_left_of_jacobson_bot {B : Type u} [Ring B]
    (hdcc : ∀ b : ℕ → B, (∀ n, ∃ c : B, b (n + 1) = c * b n) →
      ∃ N : ℕ, ∃ d : B, b N = d * b (N + 1))
    (hJ : Ring.jacobson B = ⊥) : IsSemisimpleRing B := by
  let P (u : B) : Prop := IsIdempotentElem u ∧ IsSemisimpleModule B (Ideal.span {u} : Ideal B)
  have hP0 : P 0 := ⟨IsIdempotentElem.zero, (isSemisimpleModule_iff _ _).mpr <| by
    have hsub : Subsingleton (Ideal.span ({(0 : B)} : Set B) : Ideal B) := by
      rw [Ideal.span_singleton_eq_bot.mpr rfl]; infer_instance
    exact Subsingleton.instComplementedLattice⟩
  have hstep : ∀ u : B, P u → u ≠ 1 →
      ∃ u' : B, P u' ∧ (∃ c : B, 1 - u' = c * (1 - u)) ∧ ¬ ∃ d : B, 1 - u = d * (1 - u') := by
    intro u ⟨hu_idem, hu_ss⟩ hu1
    let f : B := 1 - u
    have hf_idem : IsIdempotentElem f := hu_idem.one_sub
    have hIf_ne : (Ideal.span ({f} : Set B) : Ideal B) ≠ ⊥ := fun hbot ↦
      sub_ne_zero.mpr (Ne.symm hu1) (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self f))
    obtain ⟨m, hm_le, hm_atom⟩ := exists_atom_le_of_dcc_left hdcc hIf_ne
    obtain ⟨e', he'_idem, he'0, hm_eq⟩ := brauer_idempotent_of_isAtom hJ hm_atom
    obtain ⟨r, hr⟩ :=
      Ideal.mem_span_singleton'.mp (hm_le (hm_eq ▸ Ideal.mem_span_singleton_self e'))
    have he'u : e' * u = 0 := by
      calc e' * u = r * ((1 - u) * u) := by rw [← hr, mul_assoc]
        _ = 0 := by rw [sub_mul, one_mul, hu_idem.eq, sub_self, mul_zero]
    have he'f : e' * f = e' := by rw [mul_sub, mul_one, he'u, sub_zero]
    let e'' : B := f * e'
    have he''_idem : IsIdempotentElem e'' := show (f * e') * (f * e') = f * e' by
      calc (f * e') * (f * e') = f * (e' * f) * e' := by simp only [mul_assoc]
        _ = f * (e' * e') := by rw [he'f, mul_assoc]
        _ = f * e' := by rw [he'_idem.eq]
    have he''0 : e'' ≠ 0 := fun hzero ↦ he'0 <| by
      have he'eq : e' = u * e' := sub_eq_zero.mp <|
        calc e' - u * e' = (1 - u) * e' := by rw [sub_mul, one_mul]
          _ = 0 := hzero
      calc e' = e' * e' := he'_idem.eq.symm
        _ = (e' * u) * e' := by rw [mul_assoc]; exact congrArg (e' * ·) he'eq
        _ = 0 := by rw [he'u, zero_mul]
    have he''u : e'' * u = 0 := by dsimp [e'']; rw [mul_assoc, he'u, mul_zero]
    have hue'' : u * e'' = 0 := by
      dsimp [e'']; rw [← mul_assoc]; change u * (1 - u) * e' = 0
      rw [mul_sub, mul_one, hu_idem.eq, sub_self, zero_mul]
    have hfe'' : f * e'' = e'' := by dsimp [e'']; rw [← mul_assoc, hf_idem.eq]
    have he''f : e'' * f = e'' := by dsimp [e'']; rw [mul_assoc, he'f]
    have he''e' : e'' * e' = e'' := by dsimp [e'']; rw [mul_assoc, he'_idem.eq]
    have he'e'' : e' * e'' = e' := by dsimp [e'']; rw [← mul_assoc, he'f, he'_idem.eq]
    let eqv : (Ideal.span ({e'} : Set B) : Ideal B) ≃ₗ[B]
        (Ideal.span ({e''} : Set B) : Ideal B) :=
      { toFun := fun x ↦ ⟨x.val * e'', Ideal.mem_span_singleton'.mpr ⟨x.val, rfl⟩⟩
        map_add' := fun x y ↦ Subtype.ext (add_mul x.val y.val e'')
        map_smul' := fun b x ↦ Subtype.ext (mul_assoc b x.val e'')
        invFun := fun y ↦ ⟨y.val * e', Ideal.mem_span_singleton'.mpr ⟨y.val, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext <| by
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp x.property
          calc (x.val * e'') * e' = s * (e' * (e'' * e')) := by rw [← hs]; simp only [mul_assoc]
            _ = x.val := by rw [he''e', he'e'', hs]
        right_inv := fun y ↦ Subtype.ext <| by
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp y.property
          calc (y.val * e') * e'' = t * (e'' * (e' * e'')) := by rw [← ht]; simp only [mul_assoc]
            _ = y.val := by rw [he'e'', he''e', ht] }
    have hss_e' : IsSimpleModule B (Ideal.span ({e'} : Set B) : Ideal B) :=
      isSimpleModule_iff_isAtom.mpr (hm_eq ▸ hm_atom)
    have hss_e'' : IsSemisimpleModule B (Ideal.span ({e''} : Set B) : Ideal B) :=
      eqv.isSemisimpleModule_iff.mp inferInstance
    let u' : B := u + e''
    have hu'_idem : IsIdempotentElem u' := show (u + e'') * (u + e'') = u + e'' by
      rw [add_mul, mul_add, mul_add, hu_idem.eq, he''_idem.eq, hue'', he''u, add_zero, zero_add]
    have hspan_eq : (Ideal.span ({u'} : Set B) : Ideal B) =
        (Ideal.span ({u} : Set B) : Ideal B) ⊔ (Ideal.span ({e''} : Set B) : Ideal B) :=
      le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr <| Submodule.add_mem_sup
        (Ideal.mem_span_singleton_self u) (Ideal.mem_span_singleton_self e'')) (sup_le
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨u, by
          dsimp [u']; rw [mul_add, hu_idem.eq, hue'', add_zero]⟩))
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨e'', by
          dsimp [u']; rw [mul_add, he''u, he''_idem.eq, zero_add]⟩)))
    have hu'_ss : IsSemisimpleModule B (Ideal.span ({u'} : Set B) : Ideal B) :=
      (LinearEquiv.ofEq _ _ hspan_eq).isSemisimpleModule_iff.mpr (hu_ss.sup hss_e'')
    refine ⟨u', ⟨hu'_idem, hu'_ss⟩, ⟨1 - e'', ?_⟩, ?_⟩
    · calc 1 - u' = f - e'' * f := by dsimp [u', f]; rw [he''f]; abel
        _ = (1 - e'') * f := by rw [sub_mul, one_mul]
    · rintro ⟨d, hd⟩
      have h0 : f * e'' = 0 := by
        calc f * e'' = (d * (1 - u')) * e'' := by rw [← hd]
          _ = d * ((f - e'') * e'') := by rw [mul_assoc]; dsimp [u', f]; rw [sub_add_eq_sub_sub]
          _ = 0 := by rw [sub_mul, hfe'', he''_idem.eq, sub_self, mul_zero]
      exact he''0 (hfe''.symm.trans h0)
  by_contra hnot_ss
  have hne1 : ∀ u : B, P u → u ≠ 1 := fun u ⟨_, hu_ss⟩ hu1 ↦ hnot_ss <| by
    rw [hu1, Ideal.span_singleton_one] at hu_ss
    exact IsSemisimpleModule.congr Submodule.topEquiv.symm
  let seq : ℕ → {u : B // P u} := Nat.rec ⟨0, hP0⟩ fun _ p ↦
    let h := hstep p.val p.property (hne1 p.val p.property); ⟨h.choose, h.choose_spec.1⟩
  obtain ⟨N, d, hd⟩ := hdcc (fun n ↦ 1 - (seq n).val) fun n ↦
    (hstep (seq n).val (seq n).property (hne1 (seq n).val (seq n).property)).choose_spec.2.1
  exact (hstep (seq N).val (seq N).property
    (hne1 (seq N).val (seq N).property)).choose_spec.2.2 ⟨d, hd⟩

private lemma semisimple_and_isLeftTNilpotent_of_dcc {R : Type u} [Ring R]
    (hdcc : HasDCCPrincipalRightIdeals R) :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧
      TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R) := by
  have hJ : TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R) :=
      TauCeti.isLeftTNilpotent_iff.mpr fun a ha ↦ by
    let p : ℕ → R := fun n ↦ (List.map a (List.range n)).prod
    obtain ⟨N, r, hr⟩ := hdcc p fun n ↦ ⟨a n, by simp [p, List.range_succ]⟩
    have hprod_eq : p N * (1 - a N * r) = 0 := by
      calc p N * (1 - a N * r) = p N - (p N * a N) * r := by rw [mul_sub, mul_one, mul_assoc]
        _ = p N - p N := by
          rw [show p N * a N = p (N + 1) by simp [p, List.range_succ], hr.symm]
        _ = 0 := sub_self _
    obtain ⟨u, hu_eq⟩ : IsUnit (1 - a N * r) := by
      simpa [sub_eq_add_neg, mul_neg] using
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp (ha N) (-r))
    refine ⟨N, ?_⟩
    calc p N = (p N * (1 - a N * r)) * (↑u⁻¹ : R) := by
          rw [mul_assoc, ← hu_eq, u.mul_inv, mul_one]
      _ = 0 := by rw [hprod_eq, zero_mul]
  let Rbar := R ⧸ Ring.jacobson R
  have hdcc_bar : HasDCCPrincipalRightIdeals Rbar :=
    hasDCCPrincipalRightIdeals_of_surjective Ideal.Quotient.mk_surjective hdcc
  let B := Rbarᵐᵒᵖ
  have hdcc_B : ∀ b : ℕ → B, (∀ n, ∃ c : B, b (n + 1) = c * b n) →
      ∃ N : ℕ, ∃ d : B, b N = d * b (N + 1) := fun b hb ↦ by
    choose c hc using hb
    obtain ⟨N, d, hd⟩ := hdcc_bar (fun n ↦ (b n).unop) fun n ↦
      ⟨(c n).unop, by rw [← MulOpposite.unop_mul, ← hc n]⟩
    exact ⟨N, MulOpposite.op d, MulOpposite.unop_injective (by
      rw [MulOpposite.unop_mul, MulOpposite.unop_op]; exact hd)⟩
  have hJB : Ring.jacobson B = ⊥ := eq_bot_iff.mpr fun X hX ↦ Ideal.mem_bot.mpr <| by
    have hmem : X.unop ∈ Ring.jacobson Rbar := TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hX
    rw [Ring.jacobson_quotient_jacobson R, Ideal.mem_bot] at hmem
    exact MulOpposite.unop_injective (by simpa using hmem)
  exact ⟨isSemisimpleRing_mulOpposite_iff.mp
    (isSemisimpleRing_of_dcc_left_of_jacobson_bot hdcc_B hJB), hJ⟩

private lemma exists_isProjectiveCover_of_semisimple_isLeftTNilpotent {R : Type u} [Ring R]
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hJ : TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R))
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      TauCeti.IsProjectiveCover f := by
  classical
  let J := Ring.jacobson R
  have : TauCeti.IsSemiperfectRing R :=
    { isSemisimpleRing := hss
      exists_isIdempotentElem_eq := fun ē hē ↦ exists_isIdempotentElem_eq_of_ker_isNilpotent _
        (fun _ hx ↦ hJ.isNilpotent (Ideal.mk_ker.le hx)) ē
        (RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective ē)) hē }
  obtain ⟨k, c, hc, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := R)
  have hhead (j : Fin k) :
      IsSimpleModule R ((Ideal.span {c j} : Ideal R) ⧸
        J • (⊤ : Submodule R (Ideal.span {c j} : Ideal R))) := by
    have := hloc j; have := (hc.idem j).isLocalRing_end_of_isLocalRing_corner
    have := (hc.idem j).projective_span_singleton
    have : Module.Finite R (Ideal.span {c j} : Ideal R) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (c j))
    exact TauCeti.isSimpleModule_quotient_jacobson_smul_top_of_isLocalRing_end
  let Mbar := M ⧸ J • (⊤ : Submodule R M)
  have : IsSemisimpleModule R Mbar := TauCeti.isSemisimpleModule_quotient_smul_top R J M
  obtain ⟨s, eM, _, hs_simple⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R Mbar
  have hcov_simple (m : s) :
      ∃ (j : Fin k) (g : (Ideal.span {c j} : Ideal R) →ₗ[R] m.val),
        Function.Surjective g ∧
          LinearMap.ker g = J • (⊤ : Submodule R (Ideal.span {c j} : Ideal R)) := by
    have := hs_simple m; have := IsSimpleModule.nontrivial R m.val
    obtain ⟨j, g, hg⟩ := hc.exists_surjective_of_isSimpleModule m.val; have := hhead j
    exact ⟨j, g, hg,
      TauCeti.ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hg)⟩
  choose idx g hg hker_g using hcov_simple
  let P : Type (max u v) := Π₀ m : s, ↥(Ideal.span {c (idx m)} : Ideal R)
  have (m : s) : Module.Projective R ↥(Ideal.span {c (idx m)} : Ideal R) :=
    (hc.idem (idx m)).projective_span_singleton
  let Q : Type v := Π₀ m : s, ↥m.val
  let G : P →ₗ[R] Q := DirectSum.toModule R s Q fun m ↦ DirectSum.lof R s (fun a ↦ ↥a.val) m ∘ₗ g m
  have hG_apply (x : P) (m : s) : (G x) m = g m (x m) := by
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero]; change (0 : Q) m = g m ((0 : P) m)
      rw [DFinsupp.zero_apply, DFinsupp.zero_apply, map_zero]
    | of i v =>
      rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      rcases eq_or_ne m i with rfl | hmi
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hmi, DirectSum.of_eq_of_ne _ _ _ hmi, map_zero]
    | add x y hx hy => rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, hx, hy]
  have hG_surj : Function.Surjective G := fun y ↦ by
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero G⟩
    | of m v =>
      obtain ⟨u, hu⟩ := hg m v
      refine ⟨DirectSum.lof R s (fun a ↦ ↥(Ideal.span {c (idx a)} : Ideal R)) m u, ?_⟩
      rw [DirectSum.toModule_lof, LinearMap.comp_apply, hu, DirectSum.lof_eq_of]
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁; obtain ⟨x₂, hx₂⟩ := ih₂; exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
  have hG_ker : LinearMap.ker G ≤ J • (⊤ : Submodule R P) := fun x hx ↦ by
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hxm : x m ∈ LinearMap.ker (g m) := by
      rw [LinearMap.mem_ker, ← hG_apply x m, LinearMap.mem_ker.mp hx, DFinsupp.zero_apply]
    rw [hker_g m] at hxm
    have hmap : DirectSum.of (fun a ↦ ↥(Ideal.span {c (idx a)} : Ideal R)) m (x m) ∈
        Submodule.map (DirectSum.lof R s (fun a ↦ ↥(Ideal.span {c (idx a)} : Ideal R)) m)
          (J • (⊤ : Submodule R (Ideal.span {c (idx m)} : Ideal R))) :=
      ⟨x m, hxm, by rw [DirectSum.lof_eq_of]⟩
    rw [Submodule.map_smul'', Submodule.map_top] at hmap
    exact Submodule.smul_mono le_rfl le_top hmap
  let f₀ : P →ₗ[R] Mbar := eM.symm.toLinearMap ∘ₗ G
  have hf₀ : TauCeti.IsProjectiveCover f₀ :=
    ⟨inferInstance, eM.symm.surjective.comp hG_surj, (hJ.isSuperfluous_smul_top (M := P)).mono <| by
      rw [LinearMap.ker_comp, LinearEquiv.ker]; exact hG_ker⟩
  have hJsuper : TauCeti.IsSuperfluous (LinearMap.ker (J • (⊤ : Submodule R M)).mkQ) := by
    rw [Submodule.ker_mkQ]; exact hJ.isSuperfluous_smul_top (M := M)
  obtain ⟨f, -, hf⟩ := hf₀.exists_lift_of_surjective (Submodule.mkQ_surjective _) hJsuper
  exact ⟨P, inferInstance, inferInstance, f, hf⟩

variable (R : Type u) [Ring R]

/-- **Noncommutative Bass's Theorem P (`TFAE`)**: for any associative unital ring `R : Type u`,
the following four conditions are equivalent:
1. `R` is left perfect (`Ring.IsLeftPerfect R`);
2. `R` satisfies DCC on principal right ideals (`Ring.HasDCCPrincipalRightIdeals R`);
3. every left `R`-module `M : Type u` satisfying `Module.IsFlat R M` is projective;
4. `R ⧸ Ring.jacobson R` is semisimple and `Ring.jacobson R` is left T-nilpotent. -/
theorem isLeftPerfect_ring_tfae :
    List.TFAE [
      IsLeftPerfect R,
      HasDCCPrincipalRightIdeals R,
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.IsFlat R M → Module.Projective R M,
      IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧
        TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R)] := by
  tfae_have 1 → 3 := fun h M _ _ hM ↦ by
    obtain ⟨_, _, _, _, hf⟩ := h.exists_isProjectiveCover M
    exact projective_of_isFlat_of_isProjectiveCover hM hf
  tfae_have 3 → 2 := fun h ↦ dcc_right_of_colimit_projective fun c ↦
    h _ (isFlat_colimit_of_sequence c)
  tfae_have 2 → 4 := semisimple_and_isLeftTNilpotent_of_dcc
  tfae_have 4 → 1 := fun ⟨hss, hJ⟩ ↦
    ⟨fun M _ _ ↦ exists_isProjectiveCover_of_semisimple_isLeftTNilpotent hss hJ M⟩
  tfae_finish

end BassTheoremP

/-! ### 3. Key corollaries over left perfect rings and non-vacuity witnesses -/

section CorollariesAndWitnesses

universe u v

/-- The radical quotient `R ⧸ Ring.jacobson R` of a left perfect ring is semisimple. -/
theorem IsLeftPerfect.isSemisimpleRing_quotient_jacobson {R : Type u} [Ring R]
    [IsLeftPerfect R] : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  have h : IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧
      TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R) :=
    ((isLeftPerfect_ring_tfae R).out 1 4).mp ‹IsLeftPerfect R›
  exact h.1

/-- The Jacobson radical `Ring.jacobson R` of a left perfect ring is left T-nilpotent. -/
theorem IsLeftPerfect.isLeftTNilpotent_jacobson {R : Type u} [Ring R] [IsLeftPerfect R] :
    TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R) := by
  have h : IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧
      TauCeti.IsLeftTNilpotent (Ring.jacobson R : Set R) :=
    ((isLeftPerfect_ring_tfae R).out 1 4).mp ‹IsLeftPerfect R›
  exact h.2

/-- Every left perfect ring satisfies DCC on principal right ideals. -/
theorem IsLeftPerfect.hasDCCPrincipalRightIdeals {R : Type u} [Ring R] [IsLeftPerfect R] :
    HasDCCPrincipalRightIdeals R := ((isLeftPerfect_ring_tfae R).out 1 2).mp ‹IsLeftPerfect R›

/-- Every left `R`-module satisfying `Module.IsFlat R M` over a left perfect ring is projective. -/
theorem IsLeftPerfect.projective_of_isFlat {R : Type u} [Ring R] [IsLeftPerfect R]
    {M : Type u} [AddCommGroup M] [Module R M] (hM : Module.IsFlat R M) :
    Module.Projective R M := by
  have h : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      Module.IsFlat R N → Module.Projective R N :=
    ((isLeftPerfect_ring_tfae R).out 1 3).mp ‹IsLeftPerfect R›
  exact h M hM

/-- **Universe-polymorphic existence of projective covers**: over a left perfect ring `R : Type u`,
every left `R`-module `M : Type v` in an arbitrary universe admits a projective cover in
`Type (max u v)`. -/
theorem IsLeftPerfect.exists_isProjectiveCover_univ {R : Type u} [Ring R] [IsLeftPerfect R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      TauCeti.IsProjectiveCover f :=
  exists_isProjectiveCover_of_semisimple_isLeftTNilpotent
    IsLeftPerfect.isSemisimpleRing_quotient_jacobson IsLeftPerfect.isLeftTNilpotent_jacobson M

/-- **Bass's maximal-submodule theorem**: every nontrivial projective left `R`-module over a left
perfect ring `R` contains a maximal submodule (`IsCoatom N`). -/
theorem IsLeftPerfect.exists_coatom_of_projective {R : Type u} [Ring R] [IsLeftPerfect R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Projective R M] [Nontrivial M] :
    ∃ N : Submodule R M, IsCoatom N := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R M›
  have hnot_J : ∃ x m : M, s m x ∉ Ring.jacobson R := by
    by_contra hall; push Not at hall
    have htop : Ring.jacobson R • (⊤ : Submodule R M) = ⊤ := eq_top_iff.mpr fun m _ ↦ by
      rw [← hs m, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem_smul (hall x m) Submodule.mem_top
    exact not_subsingleton M
      (IsLeftPerfect.isLeftTNilpotent_jacobson.subsingleton_of_smul_top_eq_top htop)
  obtain ⟨x, m, hmx⟩ := hnot_J
  let g : M →ₗ[R] (R ⧸ Ring.jacobson R) :=
    (Ring.jacobson R).mkQ ∘ₗ FunLike.evalLinearMap R (M →₀ R) x ∘ₗ s
  have hgm : g m ≠ 0 := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, FunLike.evalLinearMap_apply,
      Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).not.mpr hmx
  have hnt : Nontrivial (LinearMap.range g) :=
    ⟨⟨g m, LinearMap.mem_range_self g m⟩, 0, fun h ↦ hgm (congrArg Subtype.val h)⟩
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsLeftPerfect.isSemisimpleRing_quotient_jacobson
  have : IsSemisimpleModule R (R ⧸ Ring.jacobson R) :=
    (Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top])).isSemisimpleModule_iff.mp
      (TauCeti.isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) R)
  obtain ⟨K, hK⟩ := IsCoatomic.exists_coatom (Submodule R (LinearMap.range g))
  exact ⟨K.comap g.rangeRestrict, (Submodule.isCoatom_comap_iff g.surjective_rangeRestrict).mpr hK⟩

/-- Noncommutative positive witness: `Matrix (Fin 2) (Fin 2) ℚ` is left perfect and
noncommutative. -/
theorem isLeftPerfect_matrix_two_rat :
    IsLeftPerfect (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∃ a b : Matrix (Fin 2) (Fin 2) ℚ, a * b ≠ b * a := by
  refine ⟨inferInstance, Matrix.of (fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0),
    Matrix.of (fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0), fun heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) heq
  simp [Matrix.mul_apply] at h00

/-- Negative witness: `ℤ` does not satisfy DCC on principal right ideals (via `(2 : ℤ) ^ n`). -/
theorem not_hasDCCPrincipalRightIdeals_int : ¬ HasDCCPrincipalRightIdeals ℤ := by
  intro hdcc
  obtain ⟨N, d, hd⟩ := hdcc (fun n ↦ (2 : ℤ) ^ n) fun n ↦ ⟨2, by rw [pow_succ]⟩
  have h1 : (1 : ℤ) = 2 * d := mul_left_cancel₀ (pow_ne_zero N (by decide : (2 : ℤ) ≠ 0)) <| by
    calc (2 : ℤ) ^ N * 1 = (2 : ℤ) ^ N := mul_one _
      _ = (2 : ℤ) ^ (N + 1) * d := hd
      _ = (2 : ℤ) ^ N * (2 * d) := by rw [pow_succ, mul_assoc]
  omega

end CorollariesAndWitnesses

end Ring
