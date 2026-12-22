module

public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkBorelCriterion
import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkTraceFormula
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Reduction of Dwork–Grothendieck Zeta Rationality to Torus Hypersurfaces

Completes the unconditional proof under standard Lean axioms of Dwork–Grothendieck rationality of
the Hasse–Weil zeta
function `Scheme.Hom.hasseWeilZeta` for any separated, quasi-compact, locally finite-type scheme
over a finite field, reducing the general scheme case in four steps to the $p$-adic meromorphy
theorem for torus hypersurfaces (`DworkTraceFormula`) and the Borel–Dwork rationality criterion
(`DworkBorelCriterion`):

1. **Torus hypersurfaces**: realizes the torus vanishing locus as an affine finite-type scheme,
   establishes integrality of its zeta series from the closed-point Euler product, bounds its
   coefficients exponentially, and combines `exists_entire_quotient_torusHypersurface` with
   `isIntRational_of_entire_quotient`.
2. **Affine hypersurfaces**: stratifies affine $n$-space by coordinate support into a disjoint
   union of tori, factoring the zeta series into a product of torus hypersurface zeta series.
3. **Arbitrary affine finite-type schemes**: inducts on the cardinality of a finite generating set
   of the defining ideal via inclusion–exclusion on vanishing loci.
4. **Separated quasi-compact locally finite-type schemes**: covers the scheme by finitely many
   affine opens (whose pairwise intersections are affine by separatedness) and inducts via
   Mayer–Vietoris inclusion–exclusion on rational points.

## Main results

* `AlgebraicGeometry.Dwork.dwork_hasseWeilZeta_rational_proof`: unconditional proof in Lean with
  standard axioms that
  `a.hasseWeilZeta` admits an integral rational presentation `Q(X) * Z(a, X) = P(X)` with
  `P, Q ∈ ℤ[X]` and `P.coeff 0 = Q.coeff 0 = 1`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open Finset hiding map
open scoped PowerSeries

universe u

namespace AlgebraicGeometry.Dwork

section ZetaInt
open PowerSeries

private lemma coeff_seqZeta_eq_of_eq_le {c₁ c₂ : ℕ → ℚ} {k : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ k → c₁ m = c₂ m) :
    coeff k (seqZeta c₁) = coeff k (seqZeta c₂) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simp
    · apply mul_right_cancel₀ (by positivity : ((k : ℚ) + 1) ≠ 0)
      have e₁ := congrArg (coeff k) (mk_succ_mul_seqZeta c₁)
      have e₂ := congrArg (coeff k) (mk_succ_mul_seqZeta c₂)
      simp only [coeff_derivative, coeff_mul, coeff_mk] at e₁ e₂
      rw [← e₁, ← e₂]
      refine sum_congr rfl fun p hp ↦ ?_
      have := mem_antidiagonal.mp hp
      rw [h (p.1 + 1) (by omega) (by omega), ih p.2 (by omega) fun m h1 h2 ↦ h m h1 (by omega)]

private lemma exists_int_powerSeries_eq_hasseWeilZeta {k : Type u} [Field k] [Finite k]
    {X : Scheme.{u}} (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] :
    ∃ f : ℤ⟦X⟧, constantCoeff f = 1 ∧ f.map (Int.castRingHom ℚ) = a.hasseWeilZeta := by
  classical
  let S (N : ℕ) : Finset X :=
    (range N).biUnion fun d ↦
      (a.closedPoints_residueDegree_dvd_finite (Nat.add_one_pos d)).toFinset
  have hS (N : ℕ) {x} (hx : x ∈ S N) : x ∈ closedPoints X := by
    rcases mem_biUnion.mp hx with ⟨_, _, hx⟩
    exact ((Set.Finite.mem_toFinset _).mp hx).1
  let E (N : ℕ) : ℤ⟦X⟧ := ∏ x ∈ S N, eulerFactor ℤ (a.residueDegree x)
  refine ⟨mk fun N ↦ coeff N (E N), by simp [← coeff_zero_eq_constantCoeff_apply, E, S], ?_⟩
  ext N
  rw [coeff_map, coeff_mk, ← coeff_map,
    show (E N).map (Int.castRingHom ℚ) = ∏ x ∈ S N, eulerFactor ℚ (a.residueDegree x) by
      rw [map_prod]; refine prod_congr rfl fun x _ ↦ ?_
      ext n; rw [coeff_map, coeff_eulerFactor, coeff_eulerFactor]; split_ifs <;> simp,
    prod_eulerFactor_eq_seqZeta _ _ fun x hx ↦ a.residueDegree_pos_of_mem_closedPoints (hS N hx),
    a.hasseWeilZeta_def]
  refine coeff_seqZeta_eq_of_eq_le fun m hm1 hmN ↦ ?_
  let ht := a.closedPoints_residueDegree_dvd_finite hm1
  have hfilt : (S N).filter (fun x ↦ a.residueDegree x ∣ m) = ht.toFinset := by
    ext x; simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hd⟩ ↦ ⟨hS N hx, hd⟩, fun ⟨hc, hd⟩ ↦ ⟨mem_biUnion.mpr ⟨m - 1,
      mem_range.mpr (by omega), (Set.Finite.mem_toFinset _).mpr
        ⟨hc, by rwa [Nat.sub_add_cancel hm1]⟩⟩, hd⟩⟩
  rw [hfilt, a.extensionPointCount_eq_sum_closedPoints hm1 ht, Nat.cast_sum]

end ZetaInt

section AffineAndTorus
open MvPolynomial

variable {k : Type u} [Field k] {p a : ℕ} [Fact p.Prime]

private noncomputable def affineVanishingCount (a : ℕ) (φ : k →+* ResField p) {n : ℕ}
    (S : Finset (MvPolynomial (Fin n) k)) (m : ℕ) : ℕ :=
  Nat.card {x : Fin n → ResField p //
    (∀ i, x i ∈ finFieldRoots p (a * m)) ∧ ∀ g ∈ S, eval x (map φ g) = 0}

private noncomputable abbrev affineVanishingZeta (a : ℕ) (φ : k →+* ResField p) {n : ℕ}
    (S : Finset (MvPolynomial (Fin n) k)) : ℚ⟦X⟧ :=
  PowerSeries.seqZeta fun m ↦ (affineVanishingCount a φ S m : ℚ)

variable [Finite k]

private lemma extensionPointCount_spec_eq_affineVanishingCount
    (ha : 1 ≤ a) (hcard : Nat.card k = p ^ a) (φ : k →+* ResField p)
    {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}
    (π : MvPolynomial (Fin n) k →ₐ[k] R) (hπ : Function.Surjective π)
    (S : Finset (MvPolynomial (Fin n) k)) (hS : Ideal.span (S : Set _) = RingHom.ker π.toRingHom)
    {m : ℕ} (hm : 1 ≤ m) :
    (Spec.map (CommRingCat.ofHom (algebraMap k R))).extensionPointCount m =
      affineVanishingCount a φ S m := by
  let : CharP k (ringChar k) := ringChar.charP k
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let : Algebra k (ResField p) := φ.toAlgebra
  let E := ULift.{u} (FiniteField.Extension k (ringChar k) m)
  have : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.of_finite k E
  have : IsAlgClosed (ResField p) := isAlgClosed_resField p
  let ψ : E →ₐ[k] ResField p := IsAlgClosed.lift
  let : Fintype k := Fintype.ofFinite k
  let : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = p ^ (a * m) := by
    rw [Module.card_eq_pow_finrank (K := k) (V := E), ← Nat.card_eq_fintype_card, hcard,
      (ULift.algEquiv (R := k)
        (A := FiniteField.Extension k (ringChar k) m)).toLinearEquiv.finrank_eq,
      FiniteField.finrank_extension, ← pow_mul]
  have ham := Nat.mul_pos ha hm
  have hmem (x : E) : ψ x ∈ finFieldRoots p (a * m) := by
    rw [mem_finFieldRoots_iff ham, ← map_pow, ← hcardE, FiniteField.pow_card]
  have hbij : Function.Bijective (fun x : E ↦ (⟨ψ x, hmem x⟩ : finFieldRoots p (a * m))) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ ψ.toRingHom.injective (congrArg Subtype.val h), by
        rw [hcardE, Fintype.card_coe, card_finFieldRoots ham]⟩
  have hψ_eval (u : Fin n → E) (g : MvPolynomial (Fin n) k) :
      ψ (aeval u g) = eval (fun i ↦ ψ (u i)) (map φ g) := by
    change ψ.toRingHom _ = _
    rw [aeval_def, hom_eval₂, eval_map]; congr 1; exact ψ.comp_algebraMap
  rw [Scheme.Hom.extensionPointCount_of_neZero _ m,
    Scheme.Hom.numberOfRationalPoints_spec_eq_natCard_algHom, affineVanishingCount]
  let F : (R →ₐ[k] E) → {x : Fin n → ResField p //
      (∀ i, x i ∈ finFieldRoots p (a * m)) ∧ ∀ g ∈ S, eval x (map φ g) = 0} := fun α ↦
    ⟨fun i ↦ ψ (α (π (X i))), fun _ ↦ hmem _, fun g hg ↦ by
      have hα : α.comp π = aeval fun i ↦ α (π (X i)) := MvPolynomial.algHom_ext fun _ ↦ by simp
      have hπg : π g = 0 := show g ∈ RingHom.ker π.toRingHom from hS ▸ Ideal.subset_span hg
      rw [← hψ_eval _ g, ← AlgHom.congr_fun hα g, AlgHom.comp_apply, hπg, map_zero, map_zero]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun α₁ α₂ h ↦ ?_, fun ⟨x, hxR, hxS⟩ ↦ ?_⟩)
  · apply AlgHom.ext; intro r; obtain ⟨q, rfl⟩ := hπ r
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦
      ψ.toRingHom.injective (congrFun (congrArg Subtype.val h) i) : α₁.comp π = α₂.comp π) q
  · choose u hu using fun i ↦ hbij.2 ⟨x i, hxR i⟩
    have hu' (i : Fin n) : ψ (u i) = x i := congrArg Subtype.val (hu i)
    have hker : RingHom.ker π.toRingHom ≤ RingHom.ker (aeval u).toRingHom := by
      rw [← hS, Ideal.span_le]; intro g hg
      change aeval u g = 0
      apply ψ.toRingHom.injective
      rw [map_zero]; change ψ _ = 0
      rw [hψ_eval u g]; simpa [hu'] using hxS g hg
    refine ⟨AlgHom.liftOfSurjective π hπ (aeval u) hker, Subtype.ext <| funext fun i ↦ ?_⟩
    simp [F, AlgHom.liftOfSurjective_apply, hu']

private lemma isIntRational_torusHypersurface
    (ha : 1 ≤ a) (hcard : Nat.card k = p ^ a) (φ : k →+* ResField p)
    (hφ : ∀ c : k, φ c ∈ finFieldRoots p a) {n : ℕ} (g : MvPolynomial (Fin n) k) :
    IsIntRational (PowerSeries.seqZeta fun m ↦
      (torusHypersurfaceCount p a (map φ g) m : ℚ)) := by
  classical
  let g₁ := rename Fin.succ g
  let g₂ : MvPolynomial (Fin (n + 1)) k := X 0 * (∏ i : Fin n, X i.succ) - 1
  let S : Finset (MvPolynomial (Fin (n + 1)) k) := {g₁, g₂}
  let I : Ideal (MvPolynomial (Fin (n + 1)) k) := Ideal.span (S : Set _)
  let R := MvPolynomial (Fin (n + 1)) k ⧸ I
  let aTor : Spec (.of R) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : LocallyOfFiniteType aTor := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective))
  have hS : Ideal.span (S : Set _) = RingHom.ker (Ideal.Quotient.mkₐ k I).toRingHom := by
    ext q; simp [I]
  have hcount (m : ℕ) (hm : 1 ≤ m) :
      aTor.extensionPointCount m = torusHypersurfaceCount p a (map φ g) m := by
    rw [extensionPointCount_spec_eq_affineVanishingCount ha hcard φ
      (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective S hS hm,
      affineVanishingCount, torusHypersurfaceCount_def]
    have ham := Nat.mul_pos ha hm
    let F : {x : Fin n → ResField p //
        (∀ i, x i ∈ finFieldUnits p (a * m)) ∧ eval x (map φ g) = 0} →
        {y : Fin (n + 1) → ResField p //
          (∀ j, y j ∈ finFieldRoots p (a * m)) ∧ ∀ f ∈ S, eval y (map φ f) = 0} := fun x ↦
      ⟨Fin.cons (∏ i, x.val i)⁻¹ x.val, fun j ↦ by
          cases j using Fin.cases with
          | zero =>
            rw [Fin.cons_zero, mem_finFieldRoots_iff ham, inv_pow, ← prod_pow]
            congr 1; exact prod_congr rfl fun i _ ↦
              (mem_finFieldRoots_iff ham (x.val i)).mp
                (finFieldUnits_subset_roots (x.property.1 i))
          | succ i => exact finFieldUnits_subset_roots (x.property.1 i),
        fun f hf ↦ by
          simp only [S, mem_insert, mem_singleton] at hf
          rcases hf with rfl | rfl
          · rw [map_rename, eval_rename]; simpa [g₁] using x.property.2
          · have hx0 (i : Fin n) : x.val i ≠ 0 :=
              (mem_finFieldUnits_iff_ne_zero.mp (x.property.1 i)).1
            simp [g₂, inv_mul_cancel₀ (prod_ne_zero_iff.mpr fun i _ ↦ hx0 i)]⟩
    refine Nat.card_congr (Equiv.ofBijective F ⟨fun _ _ h ↦
        Subtype.ext <| funext fun i ↦ congrFun (congrArg Subtype.val h) i.succ, fun y ↦ ?_⟩).symm
    have hprod : y.val 0 * (∏ i : Fin n, y.val i.succ) = 1 := by
      simpa [g₂, sub_eq_zero] using y.property.2 g₂ (by simp [S])
    refine ⟨⟨fun i ↦ y.val i.succ, fun i ↦ mem_finFieldUnits_iff_ne_zero.mpr ⟨fun h0 ↦ by
        rw [prod_eq_zero (mem_univ i) h0, mul_zero] at hprod; exact zero_ne_one hprod,
      y.property.1 i.succ⟩, by
        simpa [g₁, map_rename, eval_rename, Function.comp_def] using
          y.property.2 g₁ (by simp [S])⟩,
      Subtype.ext <| funext fun j ↦ Fin.cases (inv_eq_of_mul_eq_one_left hprod) (fun _ ↦ rfl) j⟩
  obtain ⟨f, hf0, hf_map⟩ := exists_int_powerSeries_eq_hasseWeilZeta aTor
  rw [aTor.hasseWeilZeta_def, PowerSeries.seqZeta_congr fun m hm ↦
    congrArg Nat.cast (hcount m (Nat.pos_of_ne_zero hm))] at hf_map
  let B : ℕ := (p ^ a) ^ n
  have htor_le (m : ℕ) (hm : 1 ≤ m) :
      (torusHypersurfaceCount p a (map φ g) m : ℚ) ≤ (B : ℚ) ^ m := by
    norm_cast; rw [torusHypersurfaceCount_def]
    calc _ ≤ Nat.card (Fin n → finFieldRoots p (a * m)) :=
          Nat.card_le_card_of_injective
            (fun x i ↦ ⟨x.val i, finFieldUnits_subset_roots (x.property.1 i)⟩)
            fun _ _ h ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)
      _ = B ^ m := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin, card_finFieldRoots (Nat.mul_pos ha hm), B, ← pow_mul]
          congr 1; ring
  obtain ⟨G, H, hG0, hG_ent, hH_ent, hGH⟩ :=
    exists_entire_quotient_torusHypersurface ha (map φ g) fun v ↦ by rw [coeff_map]; exact hφ _
  rw [← hf_map] at hGH ⊢
  refine isIntRational_of_entire_quotient p f hf0 (B := (B : ℝ))
    (by exact_mod_cast Nat.one_le_pow n (p ^ a) (Nat.pow_pos (Fact.out : p.Prime).pos))
    (fun N ↦ by
      obtain ⟨h0, hle⟩ := coeff_seqZeta_nonneg_and_le_pow (B := (B : ℚ))
        (fun _ _ ↦ Nat.cast_nonneg _) htor_le N
      rw [← hf_map, PowerSeries.coeff_map, eq_intCast] at h0 hle
      rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast hle)
    hG_ent hH_ent hG0 ?_
  rwa [show (f.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ_[p]) =
    f.map (Int.castRingHom ℂ_[p]) by ext k; simp [PowerSeries.coeff_map]] at hGH

private lemma isIntRational_affineHypersurface
    (ha : 1 ≤ a) (hcard : Nat.card k = p ^ a) (φ : k →+* ResField p)
    (hφ : ∀ c : k, φ c ∈ finFieldRoots p a) {n : ℕ} (g : MvPolynomial (Fin n) k) :
    IsIntRational (affineVanishingZeta a φ {g}) := by
  classical
  let eI (I : Finset (Fin n)) := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  let gI (I : Finset (Fin n)) : MvPolynomial (Fin I.card) k :=
    aeval (fun i : Fin n ↦ if hi : i ∈ I then X (eI I ⟨i, hi⟩) else 0) g
  let extend (I : Finset (Fin n)) (y : Fin I.card → ResField p) (i : Fin n) :=
    if hi : i ∈ I then y (eI I ⟨i, hi⟩) else 0
  have heval_gI (I : Finset (Fin n)) (y : Fin I.card → ResField p) :
      eval y (map φ (gI I)) = eval (extend I y) (map φ g) := by
    simp only [gI, aeval_def, hom_eval₂, eval_map]
    congr 1; · ext; simp
    ext i; dsimp only [extend]; split_ifs <;> simp
  have hcount (m : ℕ) (hm : 1 ≤ m) :
      affineVanishingCount a φ {g} m =
        ∑ I : Finset (Fin n), torusHypersurfaceCount p a (map φ (gI I)) m := by
    let B (I : Finset (Fin n)) := {y : Fin I.card → ResField p //
      (∀ j, y j ∈ finFieldUnits p (a * m)) ∧ eval y (map φ (gI I)) = 0}
    let : ∀ I : Finset (Fin n), Fintype (B I) := fun I ↦
      have : Finite (B I) := Finite.of_injective
        (fun y : B I ↦ fun j ↦ (⟨y.val j, y.property.1 j⟩ : finFieldUnits p (a * m)))
        fun _ _ h ↦ Subtype.ext <| funext fun j ↦ congrArg Subtype.val (congrFun h j)
      Fintype.ofFinite (B I)
    let F : (Σ I : Finset (Fin n), B I) → {x : Fin n → ResField p //
        (∀ i, x i ∈ finFieldRoots p (a * m)) ∧
        ∀ f ∈ ({g} : Finset (MvPolynomial (Fin n) k)), eval x (map φ f) = 0} := fun ⟨I, y⟩ ↦
      ⟨extend I y.val, fun i ↦ by
          dsimp only [extend]; split_ifs
          · exact finFieldUnits_subset_roots (y.property.1 _)
          · exact zero_mem_finFieldRoots (Nat.mul_pos ha hm),
        fun f hf ↦ by rw [mem_singleton.mp hf, ← heval_gI]; exact y.property.2⟩
    have hbij : Function.Bijective F := ⟨fun ⟨I₁, y₁⟩ ⟨I₂, y₂⟩ h ↦ by
      have hval : extend I₁ y₁.val = extend I₂ y₂.val := congrArg Subtype.val h
      have hsupp {I} (y : B I) (i : Fin n) : extend I y.val i ≠ 0 ↔ i ∈ I := by
        simp only [extend]; split_ifs with hi
        · exact iff_of_true (mem_finFieldUnits_iff_ne_zero.mp (y.property.1 _)).1 hi
        · simp [hi]
      obtain rfl : I₁ = I₂ := by ext i; rw [← hsupp y₁, ← hsupp y₂, hval]
      congr 1; refine Subtype.ext <| funext fun j ↦ ?_
      simpa [extend, ((eI I₁).symm j).property] using
        congrFun hval ((eI I₁).symm j).val, fun x ↦ by
      let I := univ.filter fun i ↦ x.val i ≠ 0
      have hext : extend I (fun j ↦ x.val ((eI I).symm j).val) = x.val := by
        ext i; simp only [extend, I, mem_filter, mem_univ, true_and]
        split_ifs with h; · simp
        exact (not_not.mp h).symm
      exact ⟨⟨I, ⟨_, fun j ↦ mem_finFieldUnits_iff_ne_zero.mpr
        ⟨(mem_filter.mp ((eI I).symm j).property).2, x.property.1 _⟩,
        by rw [heval_gI, hext]; exact x.property.2 g (mem_singleton_self g)⟩⟩, Subtype.ext hext⟩⟩
    rw [affineVanishingCount, Nat.card_congr (Equiv.ofBijective F hbij).symm,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [torusHypersurfaceCount_def, Nat.card_eq_fintype_card]
  rw [show affineVanishingZeta a φ {g} = ∏ I : Finset (Fin n),
      PowerSeries.seqZeta fun m ↦ (torusHypersurfaceCount p a (map φ (gI I)) m : ℚ) by
    rw [← PowerSeries.seqZeta_sum]
    exact PowerSeries.seqZeta_congr fun m hm ↦ by
      rw [hcount m (Nat.pos_of_ne_zero hm), Nat.cast_sum]]
  exact isIntRational_prod univ _ fun I _ ↦ isIntRational_torusHypersurface ha hcard φ hφ (gI I)

private lemma isIntRational_affineVanishing
    (ha : 1 ≤ a) (hcard : Nat.card k = p ^ a) (φ : k →+* ResField p)
    (hφ : ∀ c : k, φ c ∈ finFieldRoots p a) {n : ℕ} (S : Finset (MvPolynomial (Fin n) k)) :
    IsIntRational (affineVanishingZeta a φ S) := by
  classical
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    rcases N with _ | _ | N'
    · obtain rfl := card_eq_zero.mp hN
      have heq : affineVanishingZeta a φ (∅ : Finset (MvPolynomial (Fin n) k)) =
          affineVanishingZeta a φ ({0} : Finset (MvPolynomial (Fin n) k)) :=
        PowerSeries.seqZeta_congr fun m _ ↦ by simp [affineVanishingCount]
      rw [heq]; exact isIntRational_affineHypersurface ha hcard φ hφ 0
    · obtain ⟨g, rfl⟩ := card_eq_one.mp hN
      exact isIntRational_affineHypersurface ha hcard φ hφ g
    · obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
      let T := (S.erase f₁).erase f₂
      let S₁ := insert f₁ T; let S₂ := insert f₂ T; let S₁₂ := insert (f₁ * f₂) T
      have hT : T.card = N' := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hf₂⟩), card_erase_of_mem hf₁, hN]; omega
      have hS_eq : S = insert f₁ (insert f₂ T) := by
        ext g; simp only [T, mem_insert, mem_erase]
        by_cases h1 : g = f₁ <;> by_cases h2 : g = f₂ <;> simp_all
      have hinc (m : ℕ) :
          affineVanishingCount a φ S m + affineVanishingCount a φ S₁₂ m =
            affineVanishingCount a φ S₁ m + affineVanishingCount a φ S₂ m := by
        let V (W : Finset (MvPolynomial (Fin n) k)) : Set (Fin n → ResField p) :=
          {x | (∀ i, x i ∈ finFieldRoots p (a * m)) ∧ ∀ g ∈ W, eval x (map φ g) = 0}
        have hfin (W) : (V W).Finite :=
          (Fintype.piFinset fun _ : Fin n ↦ finFieldRoots p (a * m)).finite_toSet.subset
            fun x hx ↦ Fintype.mem_piFinset.mpr hx.1
        have hinter : V S₁ ∩ V S₂ = V S := by
          ext x; simp only [V, S₁, S₂, hS_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_insert,
            forall_eq_or_imp]; tauto
        have hunion : V S₁ ∪ V S₂ = V S₁₂ := by
          ext x; simp only [V, S₁, S₂, S₁₂, Set.mem_union, Set.mem_ofPred_eq, mem_insert,
            forall_eq_or_imp, map_mul, mul_eq_zero]; tauto
        change Nat.card (V S) + Nat.card (V S₁₂) = Nat.card (V S₁) + Nat.card (V S₂)
        simp only [Nat.card_coe_set_eq]
        rw [← hinter, ← hunion, add_comm]
        exact Set.ncard_union_add_ncard_inter (V S₁) (V S₂) (hfin S₁) (hfin S₂)
      exact IsIntRational.of_mul_eq
        (by rw [← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
            exact PowerSeries.seqZeta_congr fun m _ ↦ by exact_mod_cast hinc m)
        ((ih _ ((card_insert_le ..).trans_lt (by omega)) S₁ rfl).mul
          (ih _ ((card_insert_le ..).trans_lt (by omega)) S₂ rfl))
        (ih _ ((card_insert_le ..).trans_lt (by omega)) S₁₂ rfl)

private lemma affine_finite_and_isIntRational
    (ha : 1 ≤ a) (hcard : Nat.card k = p ^ a) (φ : k →+* ResField p)
    (hφ : ∀ c : k, φ c ∈ finFieldRoots p a)
    {R : CommRingCat.{u}} (b : Spec R ⟶ Spec (.of k)) [LocallyOfFiniteType b] :
    (∀ (E : Type u) [Field E] [Finite E] [Algebra k E], Finite (b.RationalPoint E)) ∧
    IsIntRational b.hasseWeilZeta := by
  let σ : CommRingCat.of k ⟶ R := Spec.preimage b
  let : Algebra k R := σ.hom.toAlgebra
  have hspec : b = Spec.map (CommRingCat.ofHom (algebraMap k R)) := (Spec.map_preimage b).symm
  have hftR : Algebra.FiniteType k R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := σ)).mp
      (by rwa [Spec.map_preimage])
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hftR
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (RingHom.ker π.toRingHom)
  refine ⟨fun E _ _ _ ↦ ?_, ?_⟩
  · have : Finite (R →ₐ[k] E) :=
      Finite.of_injective (fun (α : R →ₐ[k] E) (i : Fin n) ↦ α (π (X i))) fun α₁ α₂ h ↦ by
        ext r; obtain ⟨q, rfl⟩ := hπ r
        exact AlgHom.congr_fun
          (MvPolynomial.algHom_ext fun i ↦ congrFun h i : α₁.comp π = α₂.comp π) q
    exact Finite.of_equiv _
      ((Equiv.subtypeEquivRight fun _ ↦ by rw [hspec]).trans
        Scheme.Hom.rationalPointSpecEquivAlgHom).symm
  · have hzeta : b.hasseWeilZeta = affineVanishingZeta a φ S := by
      rw [b.hasseWeilZeta_def, hspec]
      exact PowerSeries.seqZeta_congr fun m hm ↦ congrArg Nat.cast
        (extensionPointCount_spec_eq_affineVanishingCount ha hcard φ π hπ S hS
          (Nat.pos_of_ne_zero hm))
    rw [hzeta]; exact isIntRational_affineVanishing ha hcard φ hφ S

end AffineAndTorus

section GlobalReduction
open Scheme.Hom

/-- Unconditional proof under standard Lean axioms of **Dwork–Grothendieck zeta rationality**: for
any finite field
`k` and any separated, quasi-compact, locally finite-type morphism `a : X ⟶ Spec (.of k)`, there
exist integral polynomials `P, Q : Polynomial ℤ` with constant terms `P.coeff 0 = 1` and
`Q.coeff 0 = 1` such that `(Q.map (Int.castRingHom ℚ)).toPowerSeries * a.hasseWeilZeta` equals
`(P.map (Int.castRingHom ℚ)).toPowerSeries`. -/
theorem dwork_hasseWeilZeta_rational_proof
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsSeparated a] [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ P Q : Polynomial ℤ,
      P.coeff 0 = 1 ∧
      Q.coeff 0 = 1 ∧
      (Q.map (Int.castRingHom ℚ)).toPowerSeries * a.hasseWeilZeta =
        (P.map (Int.castRingHom ℚ)).toPowerSeries := by
  classical
  let p : ℕ := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have ⟨r, φ, hr, hcard, hφ⟩ : ∃ (r : ℕ) (φ : k →+* ResField p),
      1 ≤ r ∧ Nat.card k = p ^ r ∧ ∀ x : k, φ x ∈ finFieldRoots p r := by
    let : CharP k p := ringChar.charP k
    let : Fintype k := Fintype.ofFinite k
    obtain ⟨⟨r, hr⟩, _, hc⟩ := FiniteField.card k p
    change Fintype.card k = p ^ r at hc
    let : CharP (ResField p) p := charP_resField p
    let : Algebra (ZMod p) k := ZMod.algebra k p
    let : Algebra (ZMod p) (ResField p) := ZMod.algebra (ResField p) p
    have : Algebra.IsAlgebraic (ZMod p) k := Algebra.IsAlgebraic.of_finite (ZMod p) k
    have : IsAlgClosed (ResField p) := isAlgClosed_resField p
    let φ : k →ₐ[ZMod p] ResField p := IsAlgClosed.lift
    exact ⟨r, φ.toRingHom, hr, by rwa [Nat.card_eq_fintype_card], fun x ↦ by
      rw [mem_finFieldRoots_iff hr, ← map_pow, ← hc, FiniteField.pow_card]⟩
  let pts (E : Type u) [Field E] [Algebra k E] (U : X.Opens) : Set (a.RationalPoint E) :=
    {x | x.hom (IsLocalRing.closedPoint E) ∈ (U : Set X)}
  have hrange (E : Type u) [Field E] [Algebra k E] (U : X.Opens) :
      Set.range (RationalPoint.map (L := E) (rfl : U.ι ≫ a = U.ι ≫ a)) = pts E U := by
    rw [range_rationalPointMap_of_isPreimmersion rfl, U.range_ι]
  have hinf_aff {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
      IsAffineOpen (U ⊓ V) :=
    isAffineHom_diagonal_iff.mp (inferInstance : IsAffineHom (pullback.diagonal a))
      ⊤ (isAffineOpen_top _) U (by simp) V (by simp) hU hV
  have haff {U : X.Opens} (hU : IsAffineOpen U) :
      (∀ (E : Type u) [Field E] [Finite E] [Algebra k E], (pts E U).Finite) ∧
      IsIntRational (U.ι ≫ a).hasseWeilZeta := by
    let b : Spec Γ(X, U) ⟶ Spec (.of k) := hU.isoSpec.inv ≫ U.ι ≫ a
    obtain ⟨hfin_b, hrat_b⟩ := affine_finite_and_isIntRational hr hcard φ hφ b
    have hz : (U.ι ≫ a).hasseWeilZeta = b.hasseWeilZeta :=
      hasseWeilZeta_eq_of_iso hU.isoSpec (by simp [b])
    refine ⟨fun E _ _ _ ↦ ?_, hz ▸ hrat_b⟩
    have : Finite ((U.ι ≫ a).RationalPoint E) := @Finite.of_equiv _ _ (hfin_b E)
      (rationalPointEquivOfIso E hU.isoSpec (by simp [b])).symm
    rw [← hrange E U]; exact Set.finite_range _
  have := QuasiCompact.compactSpace_of_compactSpace a
  choose U hU hxU using fun x : X ↦ show ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U from by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).is_open') (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  have hfinX (E : Type u) [Field E] [Finite E] [Algebra k E] : Finite (a.RationalPoint E) :=
    Set.finite_univ_iff.mp <|
      (t.finite_toSet.biUnion fun x _ ↦ (haff (hU x)).1 E).subset fun q _ ↦ by
        obtain ⟨x, hx, hqx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ _))
        exact Set.mem_biUnion hx hqx
  have hie (U V : X.Opens) :
      ((U ⊔ V).ι ≫ a).hasseWeilZeta * ((U ⊓ V).ι ≫ a).hasseWeilZeta =
        (U.ι ≫ a).hasseWeilZeta * (V.ι ≫ a).hasseWeilZeta := by
    simp only [hasseWeilZeta_def, ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun m hm ↦ ?_
    let : CharP k (ringChar k) := ringChar.charP k; let : NeZero m := ⟨hm⟩
    let E := ULift.{u} (FiniteField.Extension k (ringChar k) m)
    have : Finite (a.RationalPoint E) := hfinX E
    have hc (W : X.Opens) : Nat.card ((W.ι ≫ a).RationalPoint E) = (pts E W).ncard := by
      rw [← hrange E W, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.ofInjective _ (RationalPoint.map_injective_of_isPreimmersion rfl))
    simp only [extensionPointCount_of_neZero _ m, ← natCard_rationalPoint]
    rw [hc (U ⊔ V), hc (U ⊓ V), hc U, hc V]
    exact_mod_cast Set.ncard_union_add_ncard_inter (pts E U) (pts E V)
  have hind (s : Finset X.Opens) : (∀ V ∈ s, IsAffineOpen V) →
      IsIntRational ((s.sup id).ι ≫ a).hasseWeilZeta := by
    induction hN : s.card using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      intro haffs
      rcases s.eq_empty_or_nonempty with rfl | ⟨V, hV⟩
      · rw [sup_empty]
        have h0 : (((⊥ : X.Opens).ι ≫ a).hasseWeilZeta) = 1 := by
          rw [hasseWeilZeta_def, ← PowerSeries.seqZeta_zero]
          refine PowerSeries.seqZeta_congr fun m hm ↦ ?_
          let : CharP k (ringChar k) := ringChar.charP k; let : NeZero m := ⟨hm⟩
          have : IsEmpty ((⊥ : X.Opens) : Scheme.{u}) := ⟨fun x ↦ x.property⟩
          rw [extensionPointCount_of_neZero _ m, numberOfRationalPoints_of_isEmpty]; rfl
        simpa [h0] using isIntRational_one
      · let s' := s.erase V
        have hlt : s'.card < n := hN ▸ card_erase_lt_of_mem hV
        have haffV := haffs V hV
        have haffs' : ∀ W ∈ s', IsAffineOpen W := fun W hW ↦ haffs W (mem_of_mem_erase hW)
        have hinf : V ⊓ s'.sup id = (s'.image (V ⊓ ·)).sup id := by
          induction s' using Finset.induction <;> simp [inf_sup_left, *]
        have hrat_inf := ih _ (card_image_le.trans_lt hlt) _ rfl fun _ hW ↦ by
          rcases mem_image.mp hW with ⟨W', hW', rfl⟩; exact hinf_aff haffV (haffs' W' hW')
        rw [← hinf] at hrat_inf
        rw [← insert_erase hV, sup_insert, id_eq]
        exact IsIntRational.of_mul_eq (hie V _)
          ((haff haffV).2.mul (ih _ hlt _ rfl haffs')) hrat_inf
  have hrat_top : IsIntRational (((⊤ : X.Opens).ι ≫ a).hasseWeilZeta) :=
    (eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
      exact le_sup (f := id) (mem_image_of_mem U hy) hxy : (t.image U).sup id = ⊤) ▸
      hind (t.image U) fun _ hV ↦ by rcases mem_image.mp hV with ⟨x, _, rfl⟩; exact hU x
  let eTop : ((⊤ : X.Opens) : Scheme.{u}) ≅ X :=
    IsOpenImmersion.isoOfRangeEq (⊤ : X.Opens).ι (𝟙 X) (by simp)
  have heTop : eTop.hom = (⊤ : X.Opens).ι := by
    simpa [eTop] using IsOpenImmersion.isoOfRangeEq_hom_fac (⊤ : X.Opens).ι (𝟙 X) (by simp)
  rwa [← hasseWeilZeta_eq_of_iso eTop (by rw [heTop])]

end GlobalReduction

end AlgebraicGeometry.Dwork
