module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.Coherent.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Colon Ideals, Chase's Criterion, Faithfully Flat Descent, and Zariski Locality of Coherence

Building on `TauCeti.RingTheory.Coherent.Basic` and `TauCeti.RingTheory.Coherent.MvPolynomial`,
this module develops ideal-theoretic characterizations, faithfully flat descent, Zariski
local-to-global gluing, and concrete separation witnesses for coherent modules and coherent rings:

- **Colon ideals, Chase's criterion, and finite ring products**: over a left coherent ring `R`,
  the singleton colon ideal `N.colon {x}` of a finitely generated submodule `N` of a coherent
  module `M` is coherent (`TauCeti.IsCoherentRing.colon_singleton`), and over a coherent
  commutative ring the colon ideal `N.colon (K : Set M)` with respect to any finitely generated
  submodule `K` is coherent (`TauCeti.IsCoherentRing.colon_of_fg`). A commutative ring `R` is
  coherent if and only if the intersection of any two finitely generated ideals of `R` is finitely
  generated and every principal annihilator `Submodule.torsionBy R R a` is finitely generated
  (`TauCeti.isCoherentRing_iff_forall_fg_inf_and_annihilator`). For arbitrary (not necessarily
  commutative) rings, ring coherence is preserved and reflected by binary and finite indexed
  products (`TauCeti.isCoherentRing_prod_iff`, `TauCeti.IsCoherentRing.prod`,
  `TauCeti.isCoherentRing_pi_iff`, `TauCeti.IsCoherentRing.pi`).
- **Faithfully flat descent**: along a faithfully flat commutative `R`-algebra `S`, finite
  presentation (`Module.FinitePresentation.of_tensorProduct_of_faithfullyFlat`,
  `Module.finitePresentation_tensorProduct_iff_of_faithfullyFlat`) and module coherence
  (`Module.IsCoherent.of_tensorProduct_of_faithfullyFlat`) descend from `S ⊗[R] M` to `M`, and
  ring coherence descends from `S` to `R` (`TauCeti.IsCoherentRing.of_faithfullyFlat`). Since
  multivariate and univariate polynomial algebras are faithfully flat over their base ring
  (`MvPolynomial.faithfullyFlat`, `Polynomial.faithfullyFlat`), coherence of `MvPolynomial σ R` or
  `Polynomial R` descends to `R` (`TauCeti.IsCoherentRing.of_mvPolynomial`,
  `TauCeti.IsCoherentRing.of_polynomial`).
- **Zariski local-to-global principle**: over a commutative ring `R`, both `Module.IsCoherent R M`
  and `TauCeti.IsCoherentRing R` satisfy Zariski gluing across principal open coverings spanning
  the unit ideal (`Module.IsCoherent.of_localizationSpan'`,
  `Module.IsCoherent.of_localizationSpan`, `Module.isCoherent_iff_forall_localizationAway`,
  `TauCeti.IsCoherentRing.of_localizationSpan'`, `TauCeti.IsCoherentRing.of_localizationSpan`,
  `TauCeti.isCoherentRing_iff_forall_localizationAway`).
- **Non-vacuity and separation witnesses**: `MvPolynomial ℕ ℤ` is coherent yet non-Noetherian
  (`TauCeti.isCoherentRing_mvPolynomial_nat_int_and_not_noetherian`), whereas the trivial
  square-zero extension `TrivSqZeroExt ℤ (ℕ →₀ ℤ)` is a commutative ring failing coherence
  (`TauCeti.not_isCoherentRing_trivSqZeroExt_int_finsupp_nat`).

## Main declarations

- `TauCeti.IsCoherentRing.colon_singleton`, `TauCeti.IsCoherentRing.colon_of_fg`: coherence of
  colon ideals of finitely generated submodules inside coherent modules.
- `TauCeti.isCoherentRing_iff_forall_fg_inf_and_annihilator`: Chase's ideal-intersection and
  principal-annihilator criterion for coherent commutative rings.
- `TauCeti.isCoherentRing_prod_iff`, `TauCeti.IsCoherentRing.prod`,
  `TauCeti.isCoherentRing_pi_iff`, `TauCeti.IsCoherentRing.pi`: binary and finite indexed ring
  products of coherent rings.
- `Module.FinitePresentation.of_tensorProduct_of_faithfullyFlat`,
  `Module.finitePresentation_tensorProduct_iff_of_faithfullyFlat`: faithfully flat descent and
  equivalence for finitely presented modules.
- `Module.IsCoherent.of_tensorProduct_of_faithfullyFlat`,
  `TauCeti.IsCoherentRing.of_faithfullyFlat`: faithfully flat descent for coherent modules and
  coherent commutative rings.
- `MvPolynomial.faithfullyFlat`, `Polynomial.faithfullyFlat`,
  `TauCeti.IsCoherentRing.of_mvPolynomial`, `TauCeti.IsCoherentRing.of_polynomial`: faithful
  flatness of polynomial algebras and polynomial descent of ring coherence.
- `Module.IsCoherent.of_localizationSpan'`, `Module.IsCoherent.of_localizationSpan`,
  `Module.isCoherent_iff_forall_localizationAway`: Zariski local-to-global principle for coherent
  modules.
- `TauCeti.IsCoherentRing.of_localizationSpan'`, `TauCeti.IsCoherentRing.of_localizationSpan`,
  `TauCeti.isCoherentRing_iff_forall_localizationAway`: Zariski local-to-global principle for
  coherent commutative rings.
- `TauCeti.isCoherentRing_mvPolynomial_nat_int_and_not_noetherian`,
  `TauCeti.not_isCoherentRing_trivSqZeroExt_int_finsupp_nat`: concrete separation witnesses.

## References

* Thierry Coquand, *The Regular Element Property in Constructive Mathematics*, arXiv:2401.15671
  (2024) (source licensed under CC BY 4.0).
-/

public section

open TensorProduct

/-! ### Colon submodules, Chase's ideal criterion, and finite ring products -/

section ColonRing

variable {R M : Type*} [Ring R] [TauCeti.IsCoherentRing R]
  [AddCommGroup M] [Module R M] [Module.IsCoherent R M]

/-- Over a left coherent ring `R`, the singleton colon ideal `N.colon {x}` of any finitely
generated submodule `N` of a coherent left `R`-module `M` is coherent as a left `R`-module. -/
theorem TauCeti.IsCoherentRing.colon_singleton {N : Submodule R M} (hN : N.FG) (x : M) :
    Module.IsCoherent R ↥(N.colon {x}) := by
  have : Module.IsCoherent R R := TauCeti.isCoherentRing_iff.mp ‹_›
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  let φ : R →ₗ[R] M ⧸ N := N.mkQ ∘ₗ LinearMap.toSpanSingleton R M x
  have hker : N.colon {x} = LinearMap.ker φ := by
    ext r
    simp [φ, LinearMap.ker_comp]
  rw [hker]
  infer_instance

end ColonRing

section ColonAndChase

variable {R M : Type*} [CommRing R]

/-- Over a coherent commutative ring `R`, the colon ideal `N.colon (K : Set M)` of a finitely
generated submodule `N` with respect to any finitely generated submodule `K` inside a coherent
`R`-module `M` is coherent. -/
theorem TauCeti.IsCoherentRing.colon_of_fg [TauCeti.IsCoherentRing R]
    [AddCommGroup M] [Module R M] [Module.IsCoherent R M]
    {N K : Submodule R M} (hN : N.FG) (hK : K.FG) :
    Module.IsCoherent R ↥(N.colon (K : Set M)) := by
  have : Module.IsCoherent R R := TauCeti.isCoherentRing_iff.mp ‹_›
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  obtain ⟨s, hs⟩ := hK
  let φ : R →ₗ[R] (s → M ⧸ N) :=
    LinearMap.pi fun y ↦ N.mkQ ∘ₗ LinearMap.toSpanSingleton R M (y : M)
  have hker : N.colon (K : Set M) = LinearMap.ker φ := by
    rw [← hs, Submodule.colon_span]
    ext r
    simp [φ, Submodule.mem_colon, LinearMap.ker_pi, LinearMap.ker_comp]
  rw [hker]
  infer_instance

/-- **Chase's criterion for coherent commutative rings**: a commutative ring `R` is coherent if and
only if the intersection of any two finitely generated ideals of `R` is finitely generated and the
annihilator `Submodule.torsionBy R R a` of every element `a : R` is finitely generated. -/
theorem TauCeti.isCoherentRing_iff_forall_fg_inf_and_annihilator :
    TauCeti.IsCoherentRing R ↔
      (∀ ⦃I J : Ideal R⦄, I.FG → J.FG → (I ⊓ J).FG) ∧
        ∀ a : R, (Submodule.torsionBy R R a).FG := by
  constructor
  · intro hR
    have : Module.IsCoherent R R := TauCeti.isCoherentRing_iff.mp hR
    refine ⟨fun I J hI hJ ↦ ?_, fun a ↦ Submodule.isCoherent_iff_fg.mp inferInstance⟩
    have : Module.IsCoherent R I := .of_fg_submodule hI
    have : Module.IsCoherent R J := .of_fg_submodule hJ
    exact Submodule.isCoherent_iff_fg.mp inferInstance
  · rintro ⟨hinf, hann⟩
    rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
    refine ⟨inferInstance, fun n ↦ ?_⟩
    induction n with
    | zero =>
      intro f
      have hbot : LinearMap.ker f = ⊥ :=
        eq_bot_iff.mpr fun x _ ↦ by simp [Subsingleton.elim x 0]
      exact hbot ▸ Submodule.fg_bot
    | succ n ih =>
      intro f
      -- Split `Fin (n + 1) → R` as `R × (Fin n → R)` to isolate the leading coordinate.
      let e : (R × (Fin n → R)) ≃ₗ[R] (Fin (n + 1) → R) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          map_add' := fun p q ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
          map_smul' := fun r p ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
          invFun := fun v ↦ (v 0, Fin.tail v)
          left_inv := fun ⟨r, v⟩ ↦ by simp
          right_inv := fun v ↦ Fin.cons_self_tail v }
      let f' : (R × (Fin n → R)) →ₗ[R] R := f ∘ₗ e.toLinearMap
      let a : R := f' (1, 0)
      let g : (Fin n → R) →ₗ[R] R := f' ∘ₗ LinearMap.inr R R (Fin n → R)
      let φ : (R × (Fin n → R)) →ₗ[R] R :=
        LinearMap.lsmul R R a ∘ₗ LinearMap.fst R R (Fin n → R)
      have hf'_apply (r : R) (v : Fin n → R) : f' (r, v) = a * r + g v := by
        have hdecomp : ((r, v) : R × (Fin n → R)) = r • (1, 0) + (0, v) := by
          ext <;> simp
        calc
          f' (r, v) = f' (r • (1, 0) + (0, v)) := congrArg f' hdecomp
          _ = r • f' (1, 0) + f' (0, v) := by rw [map_add, map_smul]
          _ = a * r + g v := by simp [a, g, mul_comm]
      have hmap : (LinearMap.ker f').map φ = Ideal.span {a} ⊓ LinearMap.range g := by
        ext y
        simp only [Submodule.mem_map, LinearMap.mem_ker, Ideal.mem_inf, Ideal.mem_span_singleton',
          LinearMap.mem_range, φ, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.lsmul_apply, smul_eq_mul]
        constructor
        · rintro ⟨⟨r, v⟩, hrv, rfl⟩
          rw [hf'_apply] at hrv
          refine ⟨⟨r, mul_comm r a⟩, ⟨-v, ?_⟩⟩
          rw [map_neg]
          exact neg_eq_iff_add_eq_zero.mpr (add_comm (a * r) (g v) ▸ hrv)
        · rintro ⟨⟨r, rfl⟩, ⟨v, hv⟩⟩
          refine ⟨(r, -v), ?_, mul_comm a r⟩
          rw [hf'_apply, map_neg, hv, mul_comm a r, add_neg_cancel]
      have hker_inf :
          LinearMap.ker f' ⊓ LinearMap.ker φ =
            (Submodule.torsionBy R R a).prod (LinearMap.ker g) := by
        ext ⟨r, v⟩
        simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_prod,
          Submodule.mem_torsionBy_iff, φ, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.lsmul_apply, smul_eq_mul, hf'_apply]
        exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, by simpa [h₂] using h₁⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨by simp [h₁, h₂], h₁⟩⟩
      have hfg' : (LinearMap.ker f').FG := by
        refine Submodule.fg_of_fg_map_of_fg_inf_ker φ ?_ ?_
        · rw [hmap]
          exact hinf (Submodule.fg_span_singleton a) (Submodule.fg_range g)
        · rw [hker_inf]
          exact (hann a).prod (ih g)
      have hker_e : (LinearMap.ker f').map e.toLinearMap = LinearMap.ker f := by
        ext w
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, f',
          LinearMap.comp_apply]
        exact ⟨fun ⟨p, hp, hpw⟩ ↦ hpw ▸ hp,
          fun hw ↦ ⟨e.symm w, by simpa using hw, e.apply_symm_apply w⟩⟩
      exact hker_e ▸ hfg'.map e.toLinearMap

end ColonAndChase

section RingProducts

private theorem isCoherentRing_left_of_prod {R S : Type*} [Ring R] [Ring S]
    (hRS : TauCeti.IsCoherentRing (R × S)) : TauCeti.IsCoherentRing R := by
  rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker] at hRS ⊢
  refine ⟨inferInstance, fun n f₁ ↦ ?_⟩
  let f : (Fin n → R × S) →ₗ[R × S] (R × S) :=
    { toFun := fun x ↦ (f₁ (fun i ↦ (x i).1), 0)
      map_add' := fun x y ↦ Prod.ext (map_add f₁ (fun i ↦ (x i).1) (fun i ↦ (y i).1))
        (add_zero 0).symm
      map_smul' := fun p x ↦ Prod.ext (map_smul f₁ p.1 (fun i ↦ (x i).1)) (mul_zero p.2).symm }
  have : RingHomSurjective (RingHom.fst R S) := ⟨Prod.fst_surjective⟩
  let π₁ : (Fin n → R × S) →ₛₗ[RingHom.fst R S] (Fin n → R) :=
    { toFun := fun x i ↦ (x i).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap : (LinearMap.ker f).map π₁ = LinearMap.ker f₁ := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, π₁, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk_eq_zero, and_true]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨fun i ↦ (v i, 0), hv, rfl⟩⟩
  exact hmap ▸ (hRS.2 n f).map π₁

/-- For arbitrary (not necessarily commutative) rings `R` and `S`, the product ring `R × S` is left
coherent if and only if both `R` and `S` are left coherent. -/
theorem TauCeti.isCoherentRing_prod_iff {R S : Type*} [Ring R] [Ring S] :
    TauCeti.IsCoherentRing (R × S) ↔ TauCeti.IsCoherentRing R ∧ TauCeti.IsCoherentRing S := by
  refine ⟨fun h ↦ ⟨isCoherentRing_left_of_prod h,
      isCoherentRing_left_of_prod ((RingEquiv.isCoherentRing_iff RingEquiv.prodComm).mp h)⟩,
    fun ⟨hR, hS⟩ ↦ ?_⟩
  rw [TauCeti.isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker] at hR hS ⊢
  refine ⟨inferInstance, fun n f ↦ ?_⟩
  classical
  let inlVec : (Fin n → R) → (Fin n → R × S) := fun v i ↦ (v i, 0)
  let inrVec : (Fin n → S) → (Fin n → R × S) := fun w i ↦ (0, w i)
  let f₁ : (Fin n → R) →ₗ[R] R :=
    { toFun := fun v ↦ (f (inlVec v)).1
      map_add' := fun u v ↦ by
        have hadd : inlVec (u + v) = inlVec u + inlVec v := by ext i <;> simp [inlVec]
        simp [hadd, map_add]
      map_smul' := fun r v ↦ by
        have hsmul : inlVec (r • v) = ((r, (0 : S)) : R × S) • inlVec v := by
          ext i <;> simp [inlVec]
        simpa [RingHom.id_apply] using
          congrArg Prod.fst (congrArg f hsmul |>.trans (map_smul f _ _)) }
  let f₂ : (Fin n → S) →ₗ[S] S :=
    { toFun := fun w ↦ (f (inrVec w)).2
      map_add' := fun u v ↦ by
        have hadd : inrVec (u + v) = inrVec u + inrVec v := by ext i <;> simp [inrVec]
        simp [hadd, map_add]
      map_smul' := fun s w ↦ by
        have hsmul : inrVec (s • w) = (((0 : R), s) : R × S) • inrVec w := by
          ext i <;> simp [inrVec]
        simpa [RingHom.id_apply] using
          congrArg Prod.snd (congrArg f hsmul |>.trans (map_smul f _ _)) }
  have hf_inl (v : Fin n → R) : f (inlVec v) = (f₁ v, 0) := by
    have hid : inlVec v = (((1 : R), (0 : S)) : R × S) • inlVec v := by ext i <;> simp [inlVec]
    calc
      f (inlVec v) = f ((((1 : R), (0 : S)) : R × S) • inlVec v) := congrArg f hid
      _ = ((1 : R), (0 : S)) • f (inlVec v) := map_smul f _ _
      _ = (f₁ v, 0) := by ext <;> simp [f₁]
  have hf_inr (w : Fin n → S) : f (inrVec w) = (0, f₂ w) := by
    have hid : inrVec w = (((0 : R), (1 : S)) : R × S) • inrVec w := by ext i <;> simp [inrVec]
    calc
      f (inrVec w) = f ((((0 : R), (1 : S)) : R × S) • inrVec w) := congrArg f hid
      _ = ((0 : R), (1 : S)) • f (inrVec w) := map_smul f _ _
      _ = (0, f₂ w) := by ext <;> simp [f₂]
  have hf_split (x : Fin n → R × S) :
      f x = (f₁ (fun i ↦ (x i).1), f₂ (fun i ↦ (x i).2)) := by
    have hx : x = inlVec (fun i ↦ (x i).1) + inrVec (fun i ↦ (x i).2) := by
      ext i <;> simp [inlVec, inrVec]
    calc
      f x = f (inlVec (fun i ↦ (x i).1)) + f (inrVec (fun i ↦ (x i).2)) :=
        congrArg f hx |>.trans (map_add f _ _)
      _ = (f₁ (fun i ↦ (x i).1), f₂ (fun i ↦ (x i).2)) := by
        rw [hf_inl, hf_inr]
        ext <;> simp
  obtain ⟨s₁, hs₁⟩ := hR.2 n f₁
  obtain ⟨s₂, hs₂⟩ := hS.2 n f₂
  refine ⟨s₁.image inlVec ∪ s₂.image inrVec, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro x hx
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
    · have hv' : f₁ v = 0 := LinearMap.mem_ker.mp (hs₁ ▸ Submodule.subset_span hv)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hf_inl, hv', Prod.mk_zero_zero]
    · have hw' : f₂ w = 0 := LinearMap.mem_ker.mp (hs₂ ▸ Submodule.subset_span hw)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hf_inr, hw', Prod.mk_zero_zero]
  · intro x hx
    rw [LinearMap.mem_ker, hf_split, Prod.mk_eq_zero] at hx
    have hv_mem : (fun i ↦ (x i).1) ∈ Submodule.span R (s₁ : Set (Fin n → R)) := by
      rw [hs₁, LinearMap.mem_ker]
      exact hx.1
    have hw_mem : (fun i ↦ (x i).2) ∈ Submodule.span S (s₂ : Set (Fin n → S)) := by
      rw [hs₂, LinearMap.mem_ker]
      exact hx.2
    set G : Submodule (R × S) (Fin n → R × S) :=
      Submodule.span (R × S) ↑(s₁.image inlVec ∪ s₂.image inrVec)
    have hinl : inlVec (fun i ↦ (x i).1) ∈ G := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_mem
      · intro u hu
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem inlVec hu)))
      · have h0 : inlVec 0 = 0 := by ext i <;> simp [inlVec]
        exact h0 ▸ G.zero_mem
      · intro u₁ u₂ _ _ hu₁ hu₂
        have hadd : inlVec (u₁ + u₂) = inlVec u₁ + inlVec u₂ := by ext i <;> simp [inlVec]
        exact hadd ▸ G.add_mem hu₁ hu₂
      · intro r u _ hu
        have hsmul : inlVec (r • u) = ((r, (0 : S)) : R × S) • inlVec u := by
          ext i <;> simp [inlVec]
        exact hsmul ▸ G.smul_mem (r, 0) hu
    have hinr : inrVec (fun i ↦ (x i).2) ∈ G := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_mem
      · intro u hu
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem inrVec hu)))
      · have h0 : inrVec 0 = 0 := by ext i <;> simp [inrVec]
        exact h0 ▸ G.zero_mem
      · intro u₁ u₂ _ _ hu₁ hu₂
        have hadd : inrVec (u₁ + u₂) = inrVec u₁ + inrVec u₂ := by ext i <;> simp [inrVec]
        exact hadd ▸ G.add_mem hu₁ hu₂
      · intro s u _ hu
        have hsmul : inrVec (s • u) = (((0 : R), s) : R × S) • inrVec u := by
          ext i <;> simp [inrVec]
        exact hsmul ▸ G.smul_mem (0, s) hu
    have hx_eq : inlVec (fun i ↦ (x i).1) + inrVec (fun i ↦ (x i).2) = x := by
      ext i <;> simp [inlVec, inrVec]
    exact hx_eq ▸ G.add_mem hinl hinr

/-- The product of two left coherent rings is left coherent. -/
instance TauCeti.IsCoherentRing.prod {R S : Type*} [Ring R] [Ring S]
    [TauCeti.IsCoherentRing R] [TauCeti.IsCoherentRing S] :
    TauCeti.IsCoherentRing (R × S) :=
  TauCeti.isCoherentRing_prod_iff.mpr ⟨‹_›, ‹_›⟩

/-- A finite indexed product `∀ i, R i` of rings is left coherent if and only if every factor `R i`
is left coherent. -/
theorem TauCeti.isCoherentRing_pi_iff.{u, v} {ι : Type u} [Finite ι] {R : ι → Type v}
    [∀ i, Ring (R i)] :
    TauCeti.IsCoherentRing (∀ i, R i) ↔ ∀ i, TauCeti.IsCoherentRing (R i) := by
  refine (Finite.induction_empty_option
    (P := fun α ↦ ∀ (S : α → Type v) [∀ i, Ring (S i)],
      TauCeti.IsCoherentRing (∀ i, S i) ↔ ∀ i, TauCeti.IsCoherentRing (S i))
    ?_ ?_ ?_ ι) R
  · intro α β e ih S _
    rw [← RingEquiv.isCoherentRing_iff (RingEquiv.piCongrLeft S e), ih]
    exact ⟨fun h b ↦ e.apply_symm_apply b ▸ h (e.symm b), fun h a ↦ h (e a)⟩
  · intro S _
    exact ⟨fun _ i ↦ PEmpty.elim i, fun _ ↦ inferInstance⟩
  · intro α _ ih S _
    rw [RingEquiv.isCoherentRing_iff RingEquiv.piOptionEquivProd, TauCeti.isCoherentRing_prod_iff,
      ih, Option.forall]

/-- Finite indexed products of left coherent rings are left coherent. -/
instance TauCeti.IsCoherentRing.pi {ι : Type*} [Finite ι] (R : ι → Type*)
    [∀ i, Ring (R i)] [∀ i, TauCeti.IsCoherentRing (R i)] :
    TauCeti.IsCoherentRing (∀ i, R i) :=
  TauCeti.isCoherentRing_pi_iff.mpr fun _ ↦ inferInstance

end RingProducts

/-! ### Faithfully flat descent of finite presentation and coherence -/

section FaithfullyFlatDescent

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] {M : Type*} [AddCommGroup M] [Module R M]

/-- **Faithfully flat descent of finite presentation**: if `S` is a faithfully flat `R`-algebra and
`S ⊗[R] M` is finitely presented over `S`, then `M` is finitely presented over `R`. -/
theorem Module.FinitePresentation.of_tensorProduct_of_faithfullyFlat
    [Module.FinitePresentation S (S ⊗[R] M)] :
    Module.FinitePresentation R M := by
  have : Module.Finite R M := .of_finite_tensorProduct_of_faithfullyFlat S
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  have : Module.Finite S (S ⊗[R] LinearMap.ker f) :=
    LinearMap.finite_tensorProduct_ker (S := S) f hf
  have : Module.Finite R (LinearMap.ker f) := .of_finite_tensorProduct_of_faithfullyFlat S
  exact Module.finitePresentation_of_surjective f hf (Module.Finite.iff_fg.mp inferInstance)

/-- Along a faithfully flat `R`-algebra `S`, `S ⊗[R] M` is finitely presented over `S` if and only
if `M` is finitely presented over `R`. -/
theorem Module.finitePresentation_tensorProduct_iff_of_faithfullyFlat :
    Module.FinitePresentation S (S ⊗[R] M) ↔ Module.FinitePresentation R M :=
  ⟨fun _ ↦ .of_tensorProduct_of_faithfullyFlat S, fun _ ↦ inferInstance⟩

/-- **Faithfully flat descent of module coherence**: if `S` is a faithfully flat `R`-algebra and
`S ⊗[R] M` is coherent over `S`, then `M` is coherent over `R`. -/
theorem Module.IsCoherent.of_tensorProduct_of_faithfullyFlat
    (h : Module.IsCoherent S (S ⊗[R] M)) :
    Module.IsCoherent R M := by
  have : Module.Finite S (S ⊗[R] M) := ((Module.isCoherent_iff _ _).mp h).1
  refine (Module.isCoherent_iff R M).mpr
    ⟨.of_finite_tensorProduct_of_faithfullyFlat S, fun N hN ↦ ?_⟩
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
  have hinj : Function.Injective (N.subtype.baseChange S) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap N.subtype N.injective_subtype
  have : Module.IsCoherent S (S ⊗[R] N) := .of_injective (N.subtype.baseChange S) hinj
  exact .of_tensorProduct_of_faithfullyFlat S

/-- **Faithfully flat descent of ring coherence**: if `S` is a faithfully flat `R`-algebra that is
a coherent ring, then `R` is a coherent ring. -/
theorem TauCeti.IsCoherentRing.of_faithfullyFlat [TauCeti.IsCoherentRing S] :
    TauCeti.IsCoherentRing R := by
  have hS : Module.IsCoherent S S := TauCeti.isCoherentRing_iff.mp ‹_›
  exact TauCeti.isCoherentRing_iff.mpr
    (.of_tensorProduct_of_faithfullyFlat S (hS.of_equiv (AlgebraTensorModule.rid R S S).symm))

end FaithfullyFlatDescent

section PolynomialDescent

variable {R σ : Type*} [CommRing R]

/-- Every multivariate polynomial algebra `MvPolynomial σ R` is faithfully flat over `R`. -/
instance MvPolynomial.faithfullyFlat : Module.FaithfullyFlat R (MvPolynomial σ R) :=
  .of_linearEquiv R ((σ →₀ ℕ) →₀ R) (MvPolynomial.basisMonomials σ R).repr

/-- Every univariate polynomial algebra `Polynomial R` is faithfully flat over `R`. -/
instance Polynomial.faithfullyFlat : Module.FaithfullyFlat R (Polynomial R) :=
  .of_linearEquiv R (ℕ →₀ R) (Polynomial.basisMonomials R).repr

/-- If `MvPolynomial σ R` is a coherent ring for some variable type `σ`, then the base ring `R` is
coherent. -/
theorem TauCeti.IsCoherentRing.of_mvPolynomial
    (h : TauCeti.IsCoherentRing (MvPolynomial σ R)) :
    TauCeti.IsCoherentRing R :=
  have : TauCeti.IsCoherentRing (MvPolynomial σ R) := h
  TauCeti.IsCoherentRing.of_faithfullyFlat (MvPolynomial σ R)

/-- If the univariate polynomial ring `Polynomial R` is coherent, then the base ring `R` is
coherent. -/
theorem TauCeti.IsCoherentRing.of_polynomial
    (h : TauCeti.IsCoherentRing (Polynomial R)) :
    TauCeti.IsCoherentRing R :=
  have : TauCeti.IsCoherentRing (Polynomial R) := h
  TauCeti.IsCoherentRing.of_faithfullyFlat (Polynomial R)

end PolynomialDescent

/-! ### Zariski local-to-global principle for coherent modules and coherent rings -/

section ZariskiLocal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Zariski locality of coherent modules** (universal-property form): if `s : Set R` spans the
unit ideal and the localization `Mₚ g` of `M` away from `g.1` is coherent over `Rₚ g` for every
`g : s`, then `M` is coherent over `R`. -/
theorem Module.IsCoherent.of_localizationSpan' (s : Set R) (hs : Ideal.span s = ⊤)
    {Mₚ : s → Type*} [∀ g : s, AddCommGroup (Mₚ g)] [∀ g : s, Module R (Mₚ g)]
    {Rₚ : s → Type*} [∀ g : s, CommRing (Rₚ g)] [∀ g : s, Algebra R (Rₚ g)]
    [∀ g : s, IsLocalization.Away g.val (Rₚ g)]
    [∀ g : s, Module (Rₚ g) (Mₚ g)] [∀ g : s, IsScalarTower R (Rₚ g) (Mₚ g)]
    (ϕ : ∀ g : s, M →ₗ[R] Mₚ g)
    [∀ g : s, IsLocalizedModule (Submonoid.powers g.val) (ϕ g)]
    (h : ∀ g : s, Module.IsCoherent (Rₚ g) (Mₚ g)) :
    Module.IsCoherent R M := by
  have hfin : Module.Finite R M :=
    Module.Finite.of_localizationSpan' s hs ϕ fun g ↦ ((Module.isCoherent_iff _ _).mp (h g)).1
  refine (Module.isCoherent_iff R M).mpr ⟨hfin, fun N hN ↦ ?_⟩
  refine Module.FinitePresentation.of_localizationSpan' s hs
    (Rₚ := Rₚ) (fun g ↦ N.toLocalized' (Rₚ g) (Submonoid.powers g.val) (ϕ g)) fun g ↦ ?_
  exact ((Module.isCoherent_iff _ _).mp (h g)).2
    (N.localized'_fg (Rₚ g) (Submonoid.powers g.val) (ϕ g) hN)

/-- **Zariski locality of coherent modules**: if `s : Set R` spans the unit ideal and
`LocalizedModule.Away g.1 M` is coherent over `Localization.Away g.1` for every `g : s`, then `M`
is coherent over `R`. -/
theorem Module.IsCoherent.of_localizationSpan (s : Set R) (hs : Ideal.span s = ⊤)
    (h : ∀ g : s, Module.IsCoherent (Localization.Away g.val) (LocalizedModule.Away g.val M)) :
    Module.IsCoherent R M :=
  of_localizationSpan' s hs (fun g ↦ LocalizedModule.mkLinearMap (Submonoid.powers g.val) M) h

/-- For a subset `s : Set R` spanning the unit ideal of a commutative ring `R`, an `R`-module `M`
is coherent if and only if `LocalizedModule.Away g.1 M` is coherent over `Localization.Away g.1`
for every `g : s`. -/
theorem Module.isCoherent_iff_forall_localizationAway (s : Set R) (hs : Ideal.span s = ⊤) :
    Module.IsCoherent R M ↔
      ∀ g : s, Module.IsCoherent (Localization.Away g.val) (LocalizedModule.Away g.val M) :=
  ⟨fun _ g ↦ .of_isLocalizedModule (Submonoid.powers g.val)
      (LocalizedModule.mkLinearMap (Submonoid.powers g.val) M),
    Module.IsCoherent.of_localizationSpan s hs⟩

/-- **Zariski locality of coherent commutative rings** (universal-property form): if `s : Set R`
spans the unit ideal and the localization `Rₚ g` of `R` away from `g.1` is coherent for every
`g : s`, then `R` is coherent. -/
theorem TauCeti.IsCoherentRing.of_localizationSpan' (s : Set R) (hs : Ideal.span s = ⊤)
    {Rₚ : s → Type*} [∀ g : s, CommRing (Rₚ g)] [∀ g : s, Algebra R (Rₚ g)]
    [∀ g : s, IsLocalization.Away g.val (Rₚ g)]
    (h : ∀ g : s, TauCeti.IsCoherentRing (Rₚ g)) :
    TauCeti.IsCoherentRing R :=
  TauCeti.isCoherentRing_iff.mpr <|
    Module.IsCoherent.of_localizationSpan' s hs (fun g ↦ Algebra.linearMap R (Rₚ g))
      fun g ↦ TauCeti.isCoherentRing_iff.mp (h g)

/-- **Zariski locality of coherent commutative rings**: if `s : Set R` spans the unit ideal and
`Localization.Away g.1` is a coherent ring for every `g : s`, then `R` is coherent. -/
theorem TauCeti.IsCoherentRing.of_localizationSpan (s : Set R) (hs : Ideal.span s = ⊤)
    (h : ∀ g : s, TauCeti.IsCoherentRing (Localization.Away g.val)) :
    TauCeti.IsCoherentRing R :=
  of_localizationSpan' s hs h

/-- For a subset `s : Set R` spanning the unit ideal of a commutative ring `R`, `R` is a coherent
ring if and only if `Localization.Away g.1` is a coherent ring for every `g : s`. -/
theorem TauCeti.isCoherentRing_iff_forall_localizationAway (s : Set R) (hs : Ideal.span s = ⊤) :
    TauCeti.IsCoherentRing R ↔ ∀ g : s, TauCeti.IsCoherentRing (Localization.Away g.val) :=
  ⟨fun _ g ↦ TauCeti.IsCoherentRing.of_isLocalization (Submonoid.powers g.val),
    TauCeti.IsCoherentRing.of_localizationSpan s hs⟩

end ZariskiLocal

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- The infinite-variable polynomial ring `MvPolynomial ℕ ℤ` is coherent yet not Noetherian,
strictly separating `TauCeti.IsCoherentRing` from `IsNoetherianRing` on commutative integral
domains. -/
theorem TauCeti.isCoherentRing_mvPolynomial_nat_int_and_not_noetherian :
    TauCeti.IsCoherentRing (MvPolynomial ℕ ℤ) ∧ ¬ IsNoetherianRing (MvPolynomial ℕ ℤ) :=
  ⟨inferInstance, fun h ↦ @not_finite ℕ _ (MvPolynomial.isNoetherianRing_iff.mp h).2⟩

/-- The trivial square-zero extension `TrivSqZeroExt ℤ (ℕ →₀ ℤ)` is a commutative ring that is not
coherent: the principal annihilator of `TrivSqZeroExt.inr (Finsupp.single 0 1)` contains the entire
square-zero ideal `TrivSqZeroExt.inr '' ⊤` and therefore is not finitely generated. -/
theorem TauCeti.not_isCoherentRing_trivSqZeroExt_int_finsupp_nat :
    ¬ TauCeti.IsCoherentRing (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) := by
  intro hcoh
  have : Module.IsCoherent (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) :=
    TauCeti.isCoherentRing_iff.mp hcoh
  let e₀ : TrivSqZeroExt ℤ (ℕ →₀ ℤ) := TrivSqZeroExt.inr (Finsupp.single 0 1)
  have hfg : (Submodule.torsionBy (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) e₀).FG :=
    Submodule.isCoherent_iff_fg.mp inferInstance
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (s.biUnion fun y ↦ y.snd.support)
  -- Cut out the ideal of elements with zero `ℤ`-part and zero `i`-th `ℕ →₀ ℤ`-coordinate.
  let L : Ideal (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) :=
    { carrier := {z | z.fst = 0 ∧ z.snd i = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun a z hz ↦ by
        refine ⟨by simp [hz.1], ?_⟩
        rw [smul_eq_mul, TrivSqZeroExt.snd_mul, hz.1, MulOpposite.op_zero, zero_smul, add_zero,
          FunLike.coe_smul, Pi.smul_apply, hz.2, smul_zero] }
  have hle :
      Submodule.torsionBy (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) e₀ ≤ L := by
    rw [← hs, Submodule.span_le]
    intro y hy
    have htor : e₀ * y = 0 := by
      simpa [smul_eq_mul] using
        (Submodule.mem_torsionBy_iff e₀ y).mp (hs ▸ Submodule.subset_span hy)
    have hy_fst : y.fst = 0 := by
      have h0 : (e₀ * y).snd 0 = 0 := by rw [htor]; rfl
      simpa [e₀] using h0
    have hy_i : y.snd i = 0 := by
      by_contra hne
      exact hi (Finset.mem_biUnion.mpr ⟨y, hy, Finsupp.mem_support_iff.mpr hne⟩)
    exact ⟨hy_fst, hy_i⟩
  let w : TrivSqZeroExt ℤ (ℕ →₀ ℤ) := TrivSqZeroExt.inr (Finsupp.single i 1)
  have hw_tor :
      w ∈ Submodule.torsionBy (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) (TrivSqZeroExt ℤ (ℕ →₀ ℤ)) e₀ := by
    rw [Submodule.mem_torsionBy_iff, smul_eq_mul]
    exact TrivSqZeroExt.inr_mul_inr ℤ (Finsupp.single 0 1) (Finsupp.single i 1)
  have hw_L := (hle hw_tor).2
  simp [w] at hw_L

end Witnesses
