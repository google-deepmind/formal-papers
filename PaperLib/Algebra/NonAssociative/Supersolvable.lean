module

public import PaperLib.Algebra.EvolutionAlgebra.SubalgebraLattice
public import PaperLib.Algebra.NonAssociative.Frattini

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Abelian, Almost Abelian, and Supersolvable Non-Associative Algebras

Abelian algebras, almost abelian algebras, relative supersolvability of two-sided ideals,
supersolvable non-associative algebras, abelian socles, Barnes's codimension-one theorem for
maximal subalgebras, and concrete `ℚ` witnesses (`NonAssocAlgebra`).

## Main declarations

- **Abelian and almost abelian algebras**:
  `NonAssocAlgebra.IsAbelian`, `NonAssocAlgebra.isAbelian_iff_mul_eq_zero`,
  `NonAssocAlgebra.isAbelian_congr`, `NonAssocAlgebra.IsAbelian.isPhiFree`,
  `NonAssocAlgebra.IsAbelian.isDuallyAtomistic`, `NonAssocAlgebra.IsAlmostAbelian`,
  `NonAssocAlgebra.isAlmostAbelian_ideal_iff`, `NonAssocAlgebra.isAlmostAbelian_congr`.
- **Relatively supersolvable ideals and supersolvable algebras**:
  `NonAssocAlgebra.IsRelativeSupersolvable`, `NonAssocAlgebra.isRelativeSupersolvable_bot`,
  `NonAssocAlgebra.isRelativeSupersolvable_oneDim`,
  `NonAssocAlgebra.IsRelativeSupersolvable.exists_oneDim_ideal`,
  `NonAssocAlgebra.IsRelativeSupersolvable.of_le`,
  `NonAssocAlgebra.IsRelativeSupersolvable.mapOfSurjective`,
  `NonAssocAlgebra.IsRelativeSupersolvable.quotient`,
  `NonAssocAlgebra.IsRelativeSupersolvable.of_quotient`,
  `NonAssocAlgebra.IsRelativeSupersolvable.sup`,
  `NonAssocAlgebra.IsRelativeSupersolvable.finset_sup`,
  `NonAssocAlgebra.isRelativeSupersolvable_map_iff`,
  `NonAssocAlgebra.isSupersolvable_iff_isRelativeSupersolvable_top`,
  `NonAssocAlgebra.isSupersolvable_congr`,
  `NonAssocAlgebra.IsSupersolvable.isRelativeSupersolvable`,
  `NonAssocAlgebra.IsSupersolvable.quotient`,
  `NonAssocAlgebra.IsMaximalSubalgebra.map_mkQ`,
  `NonAssocAlgebra.IsSupersolvable.codim_eq_one_of_isMaximal`,
  `NonAssocAlgebra.IsSupersolvable.finrank_succ_eq_of_isMaximal`.
- **Abelian socles**:
  `NonAssocAlgebra.IsMinimalAbelianIdeal`, `NonAssocAlgebra.abelianSocle`,
  `NonAssocAlgebra.oneDimAbelianSocle`, `NonAssocAlgebra.oneDimAbelianSocle_le_abelianSocle`,
  `NonAssocAlgebra.isAbelian_abelianSocle`,
  `NonAssocAlgebra.isRelativeSupersolvable_oneDimAbelianSocle`,
  `NonAssocAlgebra.oneDimAbelianSocle_eq_abelianSocle_of_isSupersolvable`,
  `NonAssocAlgebra.inf_abelianSocle_eq_oneDimAbelianSocle_of_isRelativeSupersolvable`.
- **Nontrivial witnesses over `ℚ`**:
  `NonAssocAlgebra.alternatingPairMatrix`,
  `NonAssocAlgebra.isSupersolvable_alternatingPair`,
  `NonAssocAlgebra.isDuallyAtomistic_alternatingPair_rat`,
  `NonAssocAlgebra.isPhiFree_alternatingPair_rat`,
  `NonAssocAlgebra.frattiniSubalgebra_nilpotentPath_fin2_rat`,
  `NonAssocAlgebra.not_isPhiFree_nilpotentPath_fin2_rat`.

## References

* Manuel Ladra, Andrés Pérez-Rodríguez, *A Frattini theory for evolution algebras*,
  arXiv:2507.01935 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace NonAssocAlgebra

private lemma finiteDimensional_of_le {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {S T : Submodule K A} (h : S ≤ T) [FiniteDimensional K T] : FiniteDimensional K S :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-! ### 1. Abelian and almost abelian algebras -/

section Abelian

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A non-associative `R`-algebra `A` is abelian if `A² = ⊥`. -/
@[expose] def IsAbelian : Prop := squareSubmodule R A = ⊥

/-- Unfolding characterization of `IsAbelian`. -/
theorem isAbelian_def : IsAbelian R A = (squareSubmodule R A = ⊥) := rfl

@[simp, grind =] theorem isAbelian_iff : IsAbelian R A ↔ squareSubmodule R A = ⊥ := .rfl

/-- An algebra is abelian iff all pairwise products vanish (`∀ x y, x * y = 0`). -/
theorem isAbelian_iff_mul_eq_zero : IsAbelian R A ↔ ∀ x y : A, x * y = 0 := by
  rw [isAbelian_iff, ← le_bot_iff, squareSubmodule_def, mulSubmodule_le_iff]
  refine ⟨fun h x y ↦ (Submodule.mem_bot R).mp (h x Submodule.mem_top y Submodule.mem_top),
    fun h x _ y _ ↦ (Submodule.mem_bot R).mpr (h x y)⟩

variable {R A} in
/-- In an abelian algebra, every product `x * y` equals `0`. -/
theorem IsAbelian.mul_eq_zero (h : IsAbelian R A) (x y : A) : x * y = 0 :=
  (isAbelian_iff_mul_eq_zero R A).mp h x y

variable {R A} in
/-- Equivalence transport for `IsAbelian`. -/
theorem isAbelian_congr {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    (e : A ≃ₙₐ[R] B) : IsAbelian R A ↔ IsAbelian R B := by
  simp only [isAbelian_iff_mul_eq_zero]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    exact (map_mul e u v).symm.trans ((congrArg e (h u v)).trans (map_zero e))
  · exact e.injective <| (map_mul e x y).trans ((h (e x) (e y)).trans (map_zero e).symm)

end Abelian

section AbelianField

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Every abelian `K`-algebra is `φ`-free. -/
theorem IsAbelian.isPhiFree (h : IsAbelian K A) : IsPhiFree K A := by
  rw [isPhiFree_iff, ← le_bot_iff]
  intro x hx
  have hxF : x ∈ frattiniSubalgebra K A := frattiniIdeal_toNonUnitalSubalgebra_le K A hx
  have hxsq : x ∈ squareSubmodule K A := frattiniSubalgebra_le_squareSubmodule hxF
  rw [(isAbelian_iff K A).mp h, Submodule.mem_bot] at hxsq
  exact Ideal.mem_bot.mpr hxsq

/-- Every abelian `K`-algebra is dually atomistic. -/
theorem IsAbelian.isDuallyAtomistic (h : IsAbelian K A) : IsDuallyAtomistic K A := by
  rw [isDuallyAtomistic_iff]
  intro U _
  refine le_antisymm ?_ (le_sInf fun _ hM ↦ hM.2)
  intro x hx
  by_contra hxU
  let P : Submodule K A := U.toSubmodule ⊔ Submodule.span K {x}
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl P
  let M₀ : Submodule K A := U.toSubmodule ⊔ C
  have hmul : ∀ u v : A, u ∈ M₀ → v ∈ M₀ → u * v ∈ M₀ := fun u v _ _ ↦ by
    rw [h.mul_eq_zero u v]; exact M₀.zero_mem
  let M : NonUnitalSubalgebra K A := M₀.toNonUnitalSubalgebra hmul
  have hxM : x ∉ M := by
    intro hx0
    rcases Submodule.mem_sup.mp hx0 with ⟨u, hu, c, hc, huc⟩
    have hcP : c ∈ P := by
      rw [show c = x - u from eq_sub_of_add_eq' huc]
      exact P.sub_mem (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
        (Submodule.mem_sup_left hu)
    have hc0 : c = 0 := (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot ⟨hcP, hc⟩)
    rw [hc0, add_zero] at huc
    exact hxU (huc ▸ hu)
  have hM0_top : M₀ ⊔ Submodule.span K {x} = ⊤ := by
    have hsup := hcompl.sup_eq_top
    rw [sup_assoc, sup_comm C (Submodule.span K {x}), ← sup_assoc]
    exact hsup
  have hmax : IsMaximalSubalgebra M := by
    refine ⟨fun htop ↦ hxM (htop ▸ NonUnitalAlgebra.mem_top), fun S hMS ↦ ?_⟩
    rw [lt_iff_le_and_exists_mem_notMem] at hMS
    obtain ⟨hMS_le, y, hyS, hyM⟩ := hMS
    have hy_top : y ∈ M₀ ⊔ Submodule.span K {x} := hM0_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hy_top with ⟨m, hm, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hyM
      exact hyM hm
    have hxS : x ∈ S := by
      have hrx : r • x ∈ S := by simpa using S.sub_mem hyS (hMS_le hm)
      simpa [inv_smul_smul₀ hr0] using S.smul_mem r⁻¹ hrx
    refine NonUnitalAlgebra.eq_top_iff.mpr fun w ↦ ?_
    have hw_top : w ∈ M₀ ⊔ Submodule.span K {x} := hM0_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hw_top with ⟨m', hm', z', hz', rfl⟩
    rcases Submodule.mem_span_singleton.mp hz' with ⟨s, rfl⟩
    exact S.add_mem (hMS_le hm') (S.smul_mem s hxS)
  have hUM : U ≤ M := fun _ hu ↦ Submodule.mem_sup_left hu
  exact hxM (NonUnitalAlgebra.mem_sInf.mp hx M ⟨hmax, hUM⟩)

end AbelianField

section AlmostAbelian

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A non-associative `K`-algebra `A` is almost abelian if it is non-abelian and possesses an
abelian two-sided ideal `I` of codimension `1` (`Module.finrank K (A ⧸ I.toSubmodule) = 1`). -/
@[expose] def IsAlmostAbelian : Prop :=
  ¬ IsAbelian K A ∧
    ∃ I : Ideal K A, (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧ Module.finrank K (A ⧸ I.toSubmodule) = 1

/-- Unfolding characterization of `IsAlmostAbelian`. -/
theorem isAlmostAbelian_def :
    IsAlmostAbelian K A =
      (¬ IsAbelian K A ∧
        ∃ I : Ideal K A,
          (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧ Module.finrank K (A ⧸ I.toSubmodule) = 1) := rfl

@[simp, grind =] theorem isAlmostAbelian_iff :
    IsAlmostAbelian K A ↔
      ¬ IsAbelian K A ∧
        ∃ I : Ideal K A,
          (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧ Module.finrank K (A ⧸ I.toSubmodule) = 1 := .rfl

variable {K A} in
/-- An ideal `I : Ideal K A` has vanishing pairwise products iff `IsAbelian K ↥I`. -/
theorem isAlmostAbelian_ideal_iff (I : Ideal K A) :
    IsAbelian K I ↔ ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
  rw [isAbelian_iff_mul_eq_zero]
  exact ⟨fun h x hx y hy ↦ congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩),
    fun h x y ↦ Subtype.ext (h x.val x.property y.val y.property)⟩

variable {K A} in
/-- Equivalence transport for `IsAlmostAbelian`. -/
theorem isAlmostAbelian_congr {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) : IsAlmostAbelian K A ↔ IsAlmostAbelian K B := by
  let he : Function.Surjective (e.toNonUnitalAlgHom : A →ₙₐ[K] B) := e.surjective
  simp only [isAlmostAbelian_iff, isAbelian_congr e]
  refine and_congr_right fun _ ↦ ⟨fun ⟨I, hIab, hIcodim⟩ ↦ ?_, fun ⟨J, hJab, hJcodim⟩ ↦ ?_⟩
  · refine ⟨I.mapOfSurjective he, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (map_mul e x y).symm.trans ((congrArg e (hIab x hx y hy)).trans (map_zero e))
    · let q : (A ⧸ I.toSubmodule) ≃ₗ[K] (B ⧸ (I.mapOfSurjective he).toSubmodule) :=
        LinearEquiv.ofBijective
          (I.toSubmodule.liftQ
            ((I.mapOfSurjective he).toSubmodule.mkQ.comp (toLinearEquiv e).toLinearMap)
            (fun x hx ↦ by
              simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                Submodule.Quotient.mk_eq_zero, Ideal.mem_toSubmodule]
              exact Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩))
          ⟨by
            rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
            rintro ⟨x⟩ hx
            change (I.mapOfSurjective he).toSubmodule.mkQ (e x) = 0 at hx
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_toSubmodule,
              Ideal.mem_mapOfSurjective] at hx
            rcases hx with ⟨z, hz, hzx⟩
            have hxz : z = x := e.injective hzx
            subst hxz
            exact (Submodule.Quotient.mk_eq_zero _).mpr hz,
          fun y ↦ by
            obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
            refine ⟨I.toSubmodule.mkQ (e.symm b), ?_⟩
            change (I.mapOfSurjective he).toSubmodule.mkQ (e (e.symm b)) = _
            rw [e.apply_symm_apply]⟩
      exact q.symm.finrank_eq.trans hIcodim
  · refine ⟨J.comap e.toNonUnitalAlgHom, ?_, ?_⟩
    · intro x hx y hy
      exact e.injective <| (map_mul e x y).trans ((hJab (e x) hx (e y) hy).trans (map_zero e).symm)
    · let q : (A ⧸ (J.comap e.toNonUnitalAlgHom).toSubmodule) ≃ₗ[K] (B ⧸ J.toSubmodule) :=
        LinearEquiv.ofBijective
          ((J.comap e.toNonUnitalAlgHom).toSubmodule.liftQ
            (J.toSubmodule.mkQ.comp (toLinearEquiv e).toLinearMap)
            (fun x hx ↦ by simpa using hx))
          ⟨by
            rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
            rintro ⟨x⟩ hx
            change J.toSubmodule.mkQ (e x) = 0 at hx
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_toSubmodule] at hx
            exact (Submodule.Quotient.mk_eq_zero _).mpr hx,
          fun y ↦ by
            obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
            refine ⟨(J.comap e.toNonUnitalAlgHom).toSubmodule.mkQ (e.symm b), ?_⟩
            change J.toSubmodule.mkQ (e (e.symm b)) = J.toSubmodule.mkQ b
            rw [e.apply_symm_apply]⟩
      exact q.finrank_eq.trans hJcodim

end AlmostAbelian

/-! ### 2. Relative supersolvability and supersolvable algebras -/

section Supersolvable

variable (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A two-sided ideal `I` of `A` is `A`-supersolvable (relatively supersolvable) if `I` is
finite-dimensional and admits a complete flag `⊥ = c 0 ≤ c 1 ≤ ... ≤ c r = I` of two-sided
ideals of `A` with `Module.finrank K (c i).toSubmodule = i` for every `i`. -/
@[expose] def IsRelativeSupersolvable (I : Ideal K A) : Prop :=
  FiniteDimensional K I.toSubmodule ∧
    ∃ (r : ℕ) (c : Fin (r + 1) → Ideal K A),
      c 0 = ⊥ ∧ c (Fin.last r) = I ∧ Monotone c ∧
        ∀ i : Fin (r + 1), Module.finrank K (c i).toSubmodule = i.val

/-- Unfolding characterization of `IsRelativeSupersolvable`. -/
theorem isRelativeSupersolvable_def (I : Ideal K A) :
    IsRelativeSupersolvable K I =
      (FiniteDimensional K I.toSubmodule ∧
        ∃ (r : ℕ) (c : Fin (r + 1) → Ideal K A),
          c 0 = ⊥ ∧ c (Fin.last r) = I ∧ Monotone c ∧
            ∀ i : Fin (r + 1), Module.finrank K (c i).toSubmodule = i.val) := rfl

variable {K} in
/-- Every `A`-supersolvable ideal is finite-dimensional over `K`. -/
theorem IsRelativeSupersolvable.finiteDimensional {I : Ideal K A}
    (hI : IsRelativeSupersolvable K I) : FiniteDimensional K I.toSubmodule := hI.1

/-- The zero ideal `⊥` is always `A`-supersolvable. -/
theorem isRelativeSupersolvable_bot : IsRelativeSupersolvable K (⊥ : Ideal K A) := by
  have : FiniteDimensional K (⊥ : Ideal K A).toSubmodule :=
    inferInstanceAs (FiniteDimensional K (⊥ : Submodule K A))
  refine ⟨this, 0, fun _ ↦ ⊥, rfl, rfl, fun _ _ _ ↦ le_rfl, fun i ↦ ?_⟩
  fin_cases i
  rw [Ideal.toSubmodule_bot, finrank_bot]

/-- Every one-dimensional ideal of `A` is `A`-supersolvable. -/
theorem isRelativeSupersolvable_oneDim {I : Ideal K A}
    (hdim : Module.finrank K I.toSubmodule = 1) : IsRelativeSupersolvable K I := by
  have hfin : FiniteDimensional K I.toSubmodule :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K I.toSubmodule)
  refine ⟨hfin, 1, ![⊥, I], rfl, rfl, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · change Module.finrank K (⊥ : Submodule K A) = 0; exact finrank_bot K A
    · exact hdim

variable {K} in
/-- Every nonzero `A`-supersolvable ideal contains a one-dimensional ideal of `A`. -/
theorem IsRelativeSupersolvable.exists_oneDim_ideal {I : Ideal K A}
    (hI : IsRelativeSupersolvable K I) (hne : I ≠ ⊥) :
    ∃ L : Ideal K A, L ≤ I ∧ Module.finrank K L.toSubmodule = 1 := by
  rcases hI with ⟨_, r, c, hc0, hcr, hmono, hrank⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [← hcr, h0, hc0] at hne
    exact hne rfl
  have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  let i₁ : Fin (r + 1) := ⟨1, by omega⟩
  refine ⟨c i₁, hcr ▸ hmono (Fin.le_last i₁), hrank i₁⟩

private lemma exists_completeFlag_of_step_le_one {B : Type*} [NonUnitalNonAssocRing B]
    [Module K B] :
    ∀ (r : ℕ) (J : Ideal K B) (c : Fin (r + 1) → Ideal K B),
      FiniteDimensional K J.toSubmodule →
      c 0 = ⊥ → c (Fin.last r) = J → Monotone c →
      (∀ i : Fin r,
        Module.finrank K (c i.succ).toSubmodule ≤
          Module.finrank K (c i.castSucc).toSubmodule + 1) →
      IsRelativeSupersolvable K J := by
  intro r
  induction r with
  | zero =>
    intro J c _ hc0 hcr _ _
    have hbot : J = ⊥ := hcr.symm.trans (by simpa using hc0)
    rw [hbot]
    exact isRelativeSupersolvable_bot K
  | succ m ih =>
    intro J c hfinJ hc0 hcr hmono hstep
    let I' : Ideal K B := c (Fin.last m).castSucc
    have hI'le : I' ≤ J := hcr ▸ hmono (Fin.le_last (Fin.last m).castSucc)
    have : FiniteDimensional K I'.toSubmodule :=
      finiteDimensional_of_le (show I'.toSubmodule ≤ J.toSubmodule from hI'le)
    have hI' : IsRelativeSupersolvable K I' := by
      refine ih I' (Fin.init c) this ?_ rfl (fun i j hij ↦ hmono hij) fun i ↦ ?_
      · simpa [Fin.init] using hc0
      · exact hstep i.castSucc
    rcases hI' with ⟨_, s, d, hd0, hds, hdmono, hdrank⟩
    have hI'rank : Module.finrank K I'.toSubmodule = s := by
      rw [← hds]
      exact hdrank (Fin.last s)
    have hJstep : Module.finrank K J.toSubmodule ≤ s + 1 := by
      have hs := hstep (Fin.last m)
      rw [Fin.succ_last, hcr] at hs
      change Module.finrank K J.toSubmodule ≤ Module.finrank K I'.toSubmodule + 1 at hs
      omega
    have hsle : s ≤ Module.finrank K J.toSubmodule := by
      rw [← hI'rank]
      exact Submodule.finrank_mono (show I'.toSubmodule ≤ J.toSubmodule from hI'le)
    rcases Nat.lt_or_eq_of_le hJstep with hlt | heq
    · have hJeq : I' = J := by
        apply Ideal.toSubmodule_injective
        exact Submodule.eq_of_le_of_finrank_eq hI'le (by omega)
      exact ⟨hfinJ, s, d, hd0, hds.trans hJeq, hdmono, hdrank⟩
    · refine ⟨hfinJ, s + 1, Fin.snoc d J, ?_, ?_, ?_, ?_⟩
      · simpa [Fin.snoc] using hd0
      · simp
      · intro i j hij
        by_cases hj : j = Fin.last (s + 1)
        · subst hj
          rw [Fin.snoc_last]
          by_cases hi : i = Fin.last (s + 1)
          · subst hi; rw [Fin.snoc_last]
          · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            rw [Fin.snoc_castSucc]
            exact (hdmono (Fin.le_last i')).trans (hds ▸ hI'le)
        · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          have hi : i ≠ Fin.last (s + 1) := by
            intro hlast
            have hle := Fin.val_le_of_le hij
            rw [hlast, Fin.val_last, Fin.val_castSucc] at hle
            omega
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hdmono (Fin.castSucc_le_castSucc_iff.mp hij)
      · intro i
        by_cases hi : i = Fin.last (s + 1)
        · subst hi
          rw [Fin.snoc_last, Fin.val_last, heq]
        · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          rw [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hdrank i'

variable {K} in
/-- Every ideal `J` contained in an `A`-supersolvable ideal `I` is `A`-supersolvable. -/
theorem IsRelativeSupersolvable.of_le {I J : Ideal K A}
    (hI : IsRelativeSupersolvable K I) (hJI : J ≤ I) : IsRelativeSupersolvable K J := by
  rcases hI with ⟨_, r, c, hc0, hcr, hmono, hrank⟩
  have hfinJ : FiniteDimensional K J.toSubmodule :=
    finiteDimensional_of_le (show J.toSubmodule ≤ I.toSubmodule from hJI)
  refine exists_completeFlag_of_step_le_one K r J (fun i ↦ J ⊓ c i) hfinJ
    (by simp [hc0]) (by simp [hcr, inf_eq_left.mpr hJI])
    (fun _ _ hij ↦ inf_le_inf_left J (hmono hij)) fun i ↦ ?_
  have hcsucc_le : (c i.succ).toSubmodule ≤ I.toSubmodule := hcr ▸ hmono (Fin.le_last _)
  have : FiniteDimensional K (c i.succ).toSubmodule := finiteDimensional_of_le hcsucc_le
  have hQ_le : (J ⊓ c i.succ).toSubmodule ≤ (c i.succ).toSubmodule := inf_le_right
  have : FiniteDimensional K (J ⊓ c i.succ).toSubmodule := finiteDimensional_of_le hQ_le
  have hci_le : (c i.castSucc).toSubmodule ≤ (c i.succ).toSubmodule :=
    hmono (Fin.castSucc_le_succ i)
  have : FiniteDimensional K (c i.castSucc).toSubmodule := finiteDimensional_of_le hci_le
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (J ⊓ c i.succ).toSubmodule (c i.castSucc).toSubmodule
  have hinf_eq : (J ⊓ c i.succ).toSubmodule ⊓ (c i.castSucc).toSubmodule =
      (J ⊓ c i.castSucc).toSubmodule := by
    ext x
    simp only [Submodule.mem_inf, Ideal.mem_toSubmodule, Ideal.mem_inf]
    exact ⟨fun ⟨⟨hxJ, _⟩, hxi⟩ ↦ ⟨hxJ, hxi⟩,
      fun ⟨hxJ, hxi⟩ ↦ ⟨⟨hxJ, hci_le hxi⟩, hxi⟩⟩
  have hsup_le : (J ⊓ c i.succ).toSubmodule ⊔ (c i.castSucc).toSubmodule ≤
      (c i.succ).toSubmodule := sup_le hQ_le hci_le
  have hsup_rank : Module.finrank K
      ((J ⊓ c i.succ).toSubmodule ⊔ (c i.castSucc).toSubmodule : Submodule K A) ≤
      i.val + 1 := by
    calc Module.finrank K
          ((J ⊓ c i.succ).toSubmodule ⊔ (c i.castSucc).toSubmodule : Submodule K A)
        ≤ Module.finrank K (c i.succ).toSubmodule := Submodule.finrank_mono hsup_le
      _ = i.val + 1 := hrank i.succ
  have hcast_rank : Module.finrank K (c i.castSucc).toSubmodule = i.val := hrank i.castSucc
  rw [hinf_eq, hcast_rank] at hdim
  omega

variable {K} in
/-- Surjective algebra homomorphisms preserve relative supersolvability of ideals. -/
theorem IsRelativeSupersolvable.mapOfSurjective {B : Type*} [NonUnitalNonAssocRing B]
    [Module K B] {f : A →ₙₐ[K] B} (hf : Function.Surjective f) {I : Ideal K A}
    (hI : IsRelativeSupersolvable K I) :
    IsRelativeSupersolvable K (I.mapOfSurjective hf) := by
  rcases hI with ⟨_, r, c, hc0, hcr, hmono, hrank⟩
  have hfin_map : FiniteDimensional K (I.mapOfSurjective hf).toSubmodule := by
    rw [Ideal.toSubmodule_mapOfSurjective]
    exact Module.Finite.map I.toSubmodule (Ideal.homToLinearMap f)
  refine exists_completeFlag_of_step_le_one K r (I.mapOfSurjective hf)
    (fun i ↦ (c i).mapOfSurjective hf) hfin_map ?_ ?_ ?_ ?_
  · ext y; simp [Ideal.mem_mapOfSurjective, hc0, eq_comm]
  · simp [hcr]
  · intro i j hij y hy
    rcases Ideal.mem_mapOfSurjective.mp hy with ⟨x, hx, rfl⟩
    exact Ideal.mem_mapOfSurjective.mpr ⟨x, hmono hij hx, rfl⟩
  · intro i
    have hcsucc_le : (c i.succ).toSubmodule ≤ I.toSubmodule := hcr ▸ hmono (Fin.le_last _)
    have : FiniteDimensional K (c i.succ).toSubmodule := finiteDimensional_of_le hcsucc_le
    have hci_le : (c i.castSucc).toSubmodule ≤ (c i.succ).toSubmodule :=
      hmono (Fin.castSucc_le_succ i)
    have hci_rk : Module.finrank K (c i.castSucc).toSubmodule = i.val := by
      simpa using hrank i.castSucc
    have hcsucc_rk : Module.finrank K (c i.succ).toSubmodule = i.val + 1 := by
      simpa using hrank i.succ
    have hne : (c i.castSucc).toSubmodule ≠ (c i.succ).toSubmodule := by
      intro heq
      have hr1 := congrArg (fun M : Submodule K A ↦ Module.finrank K M) heq
      rw [hci_rk, hcsucc_rk] at hr1
      omega
    have hlt : (c i.castSucc).toSubmodule < (c i.succ).toSubmodule := lt_of_le_of_ne hci_le hne
    rw [lt_iff_le_and_exists_mem_notMem] at hlt
    obtain ⟨_, x, hx_succ, hx_not⟩ := hlt
    have hsup_eq : (c i.castSucc).toSubmodule ⊔ Submodule.span K {x} =
        (c i.succ).toSubmodule := by
      have hle : (c i.castSucc).toSubmodule ⊔ Submodule.span K {x} ≤ (c i.succ).toSubmodule :=
        sup_le hci_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_succ))
      have hlt' : (c i.castSucc).toSubmodule <
          (c i.castSucc).toSubmodule ⊔ Submodule.span K {x} := by
        refine lt_of_le_of_ne le_sup_left fun heq ↦ hx_not ?_
        exact heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
      have hrk_lt : i.val < Module.finrank K
          ↥((c i.castSucc).toSubmodule ⊔ Submodule.span K {x}) := by
        rw [← hci_rk]
        have : FiniteDimensional K ↥((c i.castSucc).toSubmodule ⊔ Submodule.span K {x}) :=
          finiteDimensional_of_le hle
        exact Submodule.finrank_lt_finrank_of_lt hlt'
      have hrk_le : Module.finrank K
          ↥((c i.castSucc).toSubmodule ⊔ Submodule.span K {x}) ≤ i.val + 1 := by
        rw [← hcsucc_rk]
        exact Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hcsucc_rk]; omega)
    have hmap_sup : ((c i.succ).mapOfSurjective hf).toSubmodule =
        ((c i.castSucc).mapOfSurjective hf).toSubmodule ⊔ Submodule.span K {f x} := by
      rw [Ideal.toSubmodule_mapOfSurjective, Ideal.toSubmodule_mapOfSurjective, ← hsup_eq,
        Submodule.map_sup, Submodule.map_span, Set.image_singleton, Ideal.homToLinearMap_apply]
    have hmap_le : ((c i.succ).mapOfSurjective hf).toSubmodule ≤
        (I.mapOfSurjective hf).toSubmodule := by
      intro y hy
      rcases Ideal.mem_mapOfSurjective.mp hy with ⟨z, hz, rfl⟩
      exact Ideal.mem_mapOfSurjective.mpr ⟨z, hcsucc_le hz, rfl⟩
    have : FiniteDimensional K ((c i.succ).mapOfSurjective hf).toSubmodule :=
      finiteDimensional_of_le hmap_le
    have hcast_le_succ : ((c i.castSucc).mapOfSurjective hf).toSubmodule ≤
        ((c i.succ).mapOfSurjective hf).toSubmodule := by
      rw [hmap_sup]; exact le_sup_left
    have : FiniteDimensional K ((c i.castSucc).mapOfSurjective hf).toSubmodule :=
      finiteDimensional_of_le hcast_le_succ
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      ((c i.castSucc).mapOfSurjective hf).toSubmodule (Submodule.span K {f x})
    have hsp : Module.finrank K (Submodule.span K {f x}) ≤ 1 := by
      by_cases hfx : f x = 0
      · rw [hfx, Submodule.span_zero_singleton, finrank_bot]; omega
      · rw [finrank_span_singleton hfx]
    rw [← hmap_sup] at hdim
    omega

variable {K} in
/-- Passage to the quotient `A ⧸ J` preserves relative supersolvability. -/
theorem IsRelativeSupersolvable.quotient {I : Ideal K A} (hI : IsRelativeSupersolvable K I)
    (J : Ideal K A) : IsRelativeSupersolvable K (I.mapOfSurjective J.mkQ_surjective) :=
  hI.mapOfSurjective J.mkQ_surjective

variable {K} in
/-- Extension of relative supersolvability: if `J ≤ I`, `J` is `A`-supersolvable, and `I / J`
is `(A ⧸ J)`-supersolvable, then `I` is `A`-supersolvable. -/
theorem IsRelativeSupersolvable.of_quotient {I J : Ideal K A} (hJI : J ≤ I)
    (hJ : IsRelativeSupersolvable K J)
    (hQ : IsRelativeSupersolvable K (I.mapOfSurjective J.mkQ_surjective)) :
    IsRelativeSupersolvable K I := by
  rcases hJ with ⟨_, r, c, hc0, hcr, hcmono, hcrank⟩
  rcases hQ with ⟨_, s, d, hd0, hds, hdmono, hdrank⟩
  let J' : Submodule K I.toSubmodule := J.toSubmodule.comap I.toSubmodule.subtype
  have hJ'_fin : FiniteDimensional K J' := by
    let e : J' ≃ₗ[K] J.toSubmodule :=
      { toFun := fun ⟨⟨x, _⟩, hxJ⟩ ↦ ⟨x, hxJ⟩
        invFun := fun ⟨x, hxJ⟩ ↦ ⟨⟨x, hJI hxJ⟩, hxJ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.symm.finiteDimensional
  have hQ_fin : FiniteDimensional K (I.toSubmodule ⧸ J') := by
    let φ : I.toSubmodule →ₗ[K] (I.mapOfSurjective J.mkQ_surjective).toSubmodule :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨J.mkQ x, Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add J.mkQ _ _)
        map_smul' := fun r _ ↦ Subtype.ext (map_smul J.mkQ r _) }
    have hsurj : Function.Surjective φ := by
      rintro ⟨y, hy⟩
      rcases Ideal.mem_mapOfSurjective.mp hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hker : LinearMap.ker φ = J' := by
      ext ⟨x, hx⟩
      simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, LinearMap.coe_mk,
        AddHom.coe_mk, Ideal.mkQ_eq_zero_iff, Submodule.mem_comap, Submodule.coe_subtype, J', φ]
      rfl
    let e : (I.toSubmodule ⧸ J') ≃ₗ[K] (I.mapOfSurjective J.mkQ_surjective).toSubmodule :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)
    exact e.symm.finiteDimensional
  have hfinI : FiniteDimensional K I.toSubmodule := by
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl J'
    have hCfin : FiniteDimensional K C :=
      (Submodule.quotientEquivOfIsCompl J' C hC).finiteDimensional
    exact (Submodule.prodEquivOfIsCompl J' C hC).finiteDimensional
  let f : Fin (r + s + 1) → Ideal K A := fun k ↦
    if hk : k.val ≤ r then c ⟨k.val, by omega⟩
    else (d ⟨k.val - r, by omega⟩).comap J.mkQ
  have hf_le_r : ∀ (k : Fin (r + s + 1)) (hk : k.val ≤ r),
      f k = c ⟨k.val, by omega⟩ := fun k hk ↦ by simp [f, hk]
  have hf_gt_r : ∀ (k : Fin (r + s + 1)) (hk : r < k.val),
      f k = (d ⟨k.val - r, by omega⟩).comap J.mkQ := fun k hk ↦ by
    have hnot : ¬ k.val ≤ r := Nat.not_le.mpr hk
    simp [f, hnot]
  have hcomap_d0 : (d 0).comap J.mkQ = J := by
    rw [hd0]
    ext x
    simp [Ideal.mem_comap, Ideal.mkQ_eq_zero_iff]
  have hcomap_ds : (d (Fin.last s)).comap J.mkQ = I := by
    rw [hds]
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_mapOfSurjective]
    refine ⟨fun ⟨y, hyI, hyx⟩ ↦ ?_, fun hxI ↦ ⟨x, hxI, rfl⟩⟩
    have hdiff : x - y ∈ J := Ideal.mkQ_eq_zero_iff.mp (by rw [map_sub, hyx, sub_self])
    simpa only [sub_add_cancel] using I.add_mem (hJI hdiff) hyI
  have hcomap_mono : ∀ {a b : Fin (s + 1)}, a ≤ b →
      (d a).comap J.mkQ ≤ (d b).comap J.mkQ := fun hab _ hx ↦ hdmono hab hx
  have hf_ge_r : ∀ (k : Fin (r + s + 1)) (hk : r ≤ k.val),
      f k = (d ⟨k.val - r, by omega⟩).comap J.mkQ := by
    intro k hk
    by_cases hkr : k.val = r
    · rw [hf_le_r k (by omega)]
      have hc_last : (⟨k.val, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext hkr
      have hd_zero : (⟨k.val - r, by omega⟩ : Fin (s + 1)) = 0 := by
        ext; simp [hkr]
      rw [hc_last, hcr, hd_zero, hcomap_d0]
    · exact hf_gt_r k (by omega)
  refine ⟨hfinI, r + s, f, ?_, ?_, ?_, ?_⟩
  · simpa [hf_le_r 0 (Nat.zero_le r)] using hc0
  · rw [hf_ge_r (Fin.last (r + s)) (by simp)]
    have hlast : (⟨(Fin.last (r + s)).val - r, by omega⟩ : Fin (s + 1)) = Fin.last s :=
      Fin.ext (by simp)
    rw [hlast]
    exact hcomap_ds
  · intro i j hij
    by_cases hi : i.val ≤ r <;> by_cases hj : j.val ≤ r
    · rw [hf_le_r i hi, hf_le_r j hj]
      exact hcmono hij
    · rw [hf_le_r i hi, hf_ge_r j (by omega)]
      have hic : c ⟨i.val, by omega⟩ ≤ J := hcr ▸ hcmono (Fin.le_last _)
      have h0d : J ≤ (d ⟨j.val - r, by omega⟩).comap J.mkQ := by
        intro x hx
        rw [← hcomap_d0] at hx
        exact hcomap_mono (Fin.zero_le _) hx
      exact hic.trans h0d
    · exfalso; exact absurd (Fin.val_le_of_le hij) (by omega)
    · rw [hf_ge_r i (by omega), hf_ge_r j (by omega)]
      exact hcomap_mono (Fin.mk_le_mk.mpr (by omega))
  · intro k
    by_cases hk : k.val ≤ r
    · rw [hf_le_r k hk]
      exact hcrank ⟨k.val, by omega⟩
    · rw [hf_ge_r k (by omega)]
      let idx : Fin (s + 1) := ⟨k.val - r, by omega⟩
      have hleI : (d idx).comap J.mkQ ≤ I := by
        intro x hx
        rw [← hcomap_ds]
        exact hcomap_mono (Fin.le_last idx) hx
      have : FiniteDimensional K ((d idx).comap J.mkQ).toSubmodule :=
        finiteDimensional_of_le (show ((d idx).comap J.mkQ).toSubmodule ≤ I.toSubmodule from hleI)
      let M := ((d idx).comap J.mkQ).toSubmodule
      let g : M →ₗ[K] A ⧸ J := (Ideal.homToLinearMap J.mkQ).comp M.subtype
      have hrange : LinearMap.range g = (d idx).toSubmodule := by
        ext y
        obtain ⟨a, rfl⟩ := J.mkQ_surjective y
        simp only [LinearMap.mem_range, Ideal.mem_toSubmodule, M, g]
        exact ⟨fun ⟨⟨u, hu⟩, hua⟩ ↦ hua ▸ hu, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩
      have hker : LinearMap.ker g = J.toSubmodule.comap M.subtype := by
        ext ⟨u, hu⟩
        change J.mkQ u = 0 ↔ u ∈ J
        exact Ideal.mkQ_eq_zero_iff
      have hJ_le : J ≤ (d idx).comap J.mkQ := by
        intro x hx
        rw [← hcomap_d0] at hx
        exact hcomap_mono (Fin.zero_le idx) hx
      have hker_iso : (LinearMap.ker g) ≃ₗ[K] J.toSubmodule :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, by simpa [hker] using hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hJ_le hx⟩, by simpa [hker] using hx⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hdim := LinearMap.finrank_range_add_finrank_ker g
      have hrkJ : Module.finrank K J.toSubmodule = r := by
        rw [← hcr]; simpa using hcrank (Fin.last r)
      have hrkD : Module.finrank K (d idx).toSubmodule = k.val - r := hdrank idx
      have hM_eq : Module.finrank K M = Module.finrank K ((d idx).comap J.mkQ).toSubmodule := rfl
      rw [hrange, hrkD, hker_iso.finrank_eq, hrkJ, hM_eq] at hdim
      change k.val - r + r = Module.finrank K ((d idx).comap J.mkQ).toSubmodule at hdim
      have hidx_eq : Module.finrank K ((d ⟨k.val - r, by omega⟩).comap J.mkQ).toSubmodule =
          Module.finrank K ((d idx).comap J.mkQ).toSubmodule := rfl
      rw [hidx_eq, ← hdim]
      omega

variable {K} in
/-- The sum `I ⊔ J` of two `A`-supersolvable ideals is `A`-supersolvable. -/
theorem IsRelativeSupersolvable.sup {I J : Ideal K A}
    (hI : IsRelativeSupersolvable K I) (hJ : IsRelativeSupersolvable K J) :
    IsRelativeSupersolvable K (I ⊔ J) := by
  refine IsRelativeSupersolvable.of_quotient le_sup_left hI ?_
  have hmap : (I ⊔ J).mapOfSurjective I.mkQ_surjective =
      J.mapOfSurjective I.mkQ_surjective := by
    ext y
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y
    simp only [Ideal.mem_mapOfSurjective]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
      refine ⟨b, hb, ?_⟩
      rw [map_add, Ideal.mkQ_eq_zero_iff.mpr ha, zero_add] at hzx
      exact hzx
    · rintro ⟨b, hb, hbx⟩
      exact ⟨b, (le_sup_right : J ≤ I ⊔ J) hb, hbx⟩
  rw [hmap]
  exact hJ.quotient I

variable {K} in
/-- Any finite supremum of `A`-supersolvable ideals is `A`-supersolvable. -/
theorem IsRelativeSupersolvable.finset_sup {ι : Type*} (s : Finset ι)
    (f : ι → Ideal K A) (hf : ∀ i ∈ s, IsRelativeSupersolvable K (f i)) :
    IsRelativeSupersolvable K (s.sup f) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isRelativeSupersolvable_bot K
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a t)).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {K} in
/-- Isomorphism transport for `IsRelativeSupersolvable`. -/
theorem isRelativeSupersolvable_map_iff {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (I : Ideal K A) :
    IsRelativeSupersolvable K (I.mapOfSurjective (f := e.toNonUnitalAlgHom)
      (e.surjective : Function.Surjective (e.toNonUnitalAlgHom : A →ₙₐ[K] B))) ↔
      IsRelativeSupersolvable K I := by
  let he : Function.Surjective (e.toNonUnitalAlgHom : A →ₙₐ[K] B) := e.surjective
  let hes : Function.Surjective (e.symm.toNonUnitalAlgHom : B →ₙₐ[K] A) := e.symm.surjective
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapOfSurjective he⟩
  have heq : (I.mapOfSurjective he).mapOfSurjective hes = I := by
    ext x
    rw [Ideal.mem_mapOfSurjective]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨e x, Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩,
      e.symm_apply_apply x⟩⟩
    rw [Ideal.mem_mapOfSurjective] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    have hzx : z = x := by
      rw [← hxy, ← hyz]
      exact (e.symm_apply_apply z).symm
    exact hzx ▸ hz
  rw [← heq]
  exact h.mapOfSurjective hes

end Supersolvable

section IsSupersolvable

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A non-associative `K`-algebra `A` is supersolvable iff its top ideal `⊤` is
`A`-supersolvable. -/
theorem isSupersolvable_iff_isRelativeSupersolvable_top :
    IsSupersolvable K A ↔ IsRelativeSupersolvable K (⊤ : Ideal K A) := by
  rw [isSupersolvable_iff]
  refine ⟨fun ⟨n, I, h0, htop, hstep, hideal⟩ ↦ ?_, fun ⟨_, r, c, hc0, hcr, hmono, hrank⟩ ↦ ?_⟩
  · have hrank : ∀ (k : ℕ) (hk : k < n + 1), Module.finrank K (I ⟨k, hk⟩) = k := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hz : (⟨0, hk⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
        rw [hz, h0, finrank_bot]
      | succ k ih =>
        intro hk
        have hk' : k < n := Nat.lt_of_succ_lt_succ hk
        have hs := (hstep ⟨k, hk'⟩).2
        have h1 : (⟨k, hk'⟩ : Fin n).castSucc =
            ⟨k, Nat.lt_trans hk' (Nat.lt_succ_self n)⟩ := Fin.ext rfl
        have h2 : (⟨k, hk'⟩ : Fin n).succ = ⟨k + 1, hk⟩ := Fin.ext rfl
        rw [h1, h2] at hs
        rw [hs, ih (Nat.lt_trans hk' (Nat.lt_succ_self n))]
    have hfin : FiniteDimensional K (⊤ : Ideal K A).toSubmodule := by
      rcases n with _ | m
      · have hbot_top : (⊥ : Submodule K A) = ⊤ := h0.symm.trans htop
        have : Subsingleton (⊤ : Ideal K A).toSubmodule := ⟨fun x y ↦ Subtype.ext (by
          have hx : x.val ∈ (⊥ : Submodule K A) := hbot_top ▸ Submodule.mem_top
          have hy : y.val ∈ (⊥ : Submodule K A) := hbot_top ▸ Submodule.mem_top
          rw [Submodule.mem_bot] at hx hy
          rw [hx, hy])⟩
        exact ⟨⟨∅, by
          ext x
          rw [Subsingleton.elim x 0]
          exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.zero_mem _⟩⟩⟩
      · have hpos : 0 < Module.finrank K (⊤ : Ideal K A).toSubmodule := by
          rw [Ideal.toSubmodule_top, ← htop, hrank (m + 1) (Nat.lt_succ_self (m + 1))]
          omega
        exact Module.finite_of_finrank_pos hpos
    have hmono_nat : ∀ a b : ℕ, a ≤ b → ∀ (ha : a < n + 1) (hb : b < n + 1),
        I ⟨a, ha⟩ ≤ I ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro _ _; exact le_rfl
      | @step b _ ih =>
        intro ha hb
        have hb' : b < n := Nat.lt_of_succ_lt_succ hb
        exact (ih ha (Nat.lt_trans hb' (Nat.lt_succ_self n))).trans (hstep ⟨b, hb'⟩).1.le
    refine ⟨hfin, n, fun i ↦ ⟨I i, hideal i⟩, Ideal.toSubmodule_injective h0,
      Ideal.toSubmodule_injective htop, fun i j hij ↦ hmono_nat i.val j.val hij i.isLt j.isLt,
      fun i ↦ hrank i.val i.isLt⟩
  · refine ⟨r, fun i ↦ (c i).toSubmodule, ?_, ?_, fun k ↦ ⟨?_, ?_⟩,
      fun k ↦ (c k).isTwoSidedIdealSubmodule_toSubmodule⟩
    · dsimp only
      rw [hc0, Ideal.toSubmodule_bot]
    · dsimp only
      rw [show (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r from rfl, hcr,
        Ideal.toSubmodule_top]
    · refine lt_of_le_of_ne (hmono (Fin.castSucc_le_succ k)) fun heq ↦ ?_
      have hrk := congrArg (fun M : Submodule K A ↦ Module.finrank K M) heq
      rw [hrank k.castSucc, hrank k.succ] at hrk
      simp at hrk
    · rw [hrank k.succ, hrank k.castSucc]
      simp

variable {K A} in
/-- Every supersolvable `K`-algebra is finite-dimensional. -/
theorem IsSupersolvable.finiteDimensional (h : IsSupersolvable K A) : FiniteDimensional K A := by
  have : FiniteDimensional K (⊤ : Ideal K A).toSubmodule :=
    ((isSupersolvable_iff_isRelativeSupersolvable_top K A).mp h).finiteDimensional
  rw [Ideal.toSubmodule_top] at this
  exact (Submodule.topEquiv (R := K) (M := A)).finiteDimensional

variable {K A} in
/-- In a supersolvable algebra, every ideal `I` is `A`-supersolvable. -/
theorem IsSupersolvable.isRelativeSupersolvable (h : IsSupersolvable K A) (I : Ideal K A) :
    IsRelativeSupersolvable K I :=
  IsRelativeSupersolvable.of_le
    ((isSupersolvable_iff_isRelativeSupersolvable_top K A).mp h) le_top

variable {K A} in
/-- Equivalence transport for `IsSupersolvable`. -/
theorem isSupersolvable_congr {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) : IsSupersolvable K A ↔ IsSupersolvable K B := by
  let he : Function.Surjective (e.toNonUnitalAlgHom : A →ₙₐ[K] B) := e.surjective
  have htop : (⊤ : Ideal K A).mapOfSurjective he = ⊤ := by
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    simp only [Ideal.mem_top, iff_true]
    exact Ideal.mem_mapOfSurjective.mpr ⟨a, trivial, rfl⟩
  rw [isSupersolvable_iff_isRelativeSupersolvable_top,
    isSupersolvable_iff_isRelativeSupersolvable_top, ← htop]
  exact (isRelativeSupersolvable_map_iff e ⊤).symm

variable {K A} in
/-- Every quotient `A ⧸ I` of a supersolvable algebra `A` is supersolvable. -/
theorem IsSupersolvable.quotient (h : IsSupersolvable K A) (I : Ideal K A) :
    IsSupersolvable K (A ⧸ I) := by
  have htop : (⊤ : Ideal K A).mapOfSurjective I.mkQ_surjective = ⊤ := by
    ext y
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y
    simp only [Ideal.mem_top, iff_true]
    exact Ideal.mem_mapOfSurjective.mpr ⟨x, trivial, rfl⟩
  rw [isSupersolvable_iff_isRelativeSupersolvable_top, ← htop]
  exact IsRelativeSupersolvable.quotient
    ((isSupersolvable_iff_isRelativeSupersolvable_top K A).mp h) I

end IsSupersolvable

section BarnesCodimOne

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- If `M` is a maximal subalgebra containing a two-sided ideal `I`, then `M.map I.mkQ` is a
maximal subalgebra of `A ⧸ I`. -/
theorem IsMaximalSubalgebra.map_mkQ {M : NonUnitalSubalgebra K A} {I : Ideal K A}
    (hM : IsMaximalSubalgebra M) (hIM : I.toNonUnitalSubalgebra ≤ M) :
    IsMaximalSubalgebra (M.map I.mkQ) := by
  refine ⟨fun htop ↦ hM.ne_top ?_, fun T hMT ↦ ?_⟩
  · refine NonUnitalAlgebra.eq_top_iff.mpr fun a ↦ ?_
    have ha : I.mkQ a ∈ M.map I.mkQ := htop ▸ NonUnitalAlgebra.mem_top
    obtain ⟨z, hz, hza⟩ := NonUnitalSubalgebra.mem_map.mp ha
    have haz : a - z ∈ I := Ideal.mkQ_eq_zero_iff.mp (by rw [map_sub, hza, sub_self])
    simpa only [sub_add_cancel] using add_mem (hIM haz) hz
  · have hlt : M < T.comap I.mkQ := by
      refine lt_of_le_of_ne (fun x hx ↦ (NonUnitalSubalgebra.mem_comap ..).mpr
        (hMT.le (NonUnitalSubalgebra.mem_map.mpr ⟨x, hx, rfl⟩))) fun heq ↦ hMT.ne ?_
      refine SetLike.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := I.mkQ_surjective y
      refine ⟨fun hy ↦ hMT.le hy, fun hy ↦ ?_⟩
      rw [NonUnitalSubalgebra.mem_map]
      exact ⟨x, heq ▸ (NonUnitalSubalgebra.mem_comap ..).mpr hy, rfl⟩
    have htop := hM.2 _ hlt
    refine NonUnitalAlgebra.eq_top_iff.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y
    exact (NonUnitalSubalgebra.mem_comap ..).mp (htop ▸ NonUnitalAlgebra.mem_top)

private lemma codim_eq_one_of_isMaximal_aux :
    ∀ n : ℕ, ∀ (A : Type*) [NonUnitalNonAssocRing A] [Module K A]
      [IsScalarTower K A A] [SMulCommClass K A A],
      IsSupersolvable K A → Module.finrank K A = n →
      ∀ M : NonUnitalSubalgebra K A, IsMaximalSubalgebra M →
        Module.finrank K (A ⧸ M.toSubmodule) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ _ hA hrank M hM
    have hnt : Nontrivial A := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hM.ne_top
      exact NonUnitalAlgebra.eq_top_iff.mpr fun a ↦ (Subsingleton.elim a 0) ▸ M.zero_mem
    have htop_ne : (⊤ : Ideal K A) ≠ ⊥ := by
      intro hbot
      obtain ⟨a, ha⟩ := exists_ne (0 : A)
      have ha' : a = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_top a)
      exact ha ha'
    obtain ⟨I, _, hIdim⟩ := (hA.isRelativeSupersolvable ⊤).exists_oneDim_ideal htop_ne
    by_cases hIM : I.toNonUnitalSubalgebra ≤ M
    · have hM' : IsMaximalSubalgebra (M.map I.mkQ) := hM.map_mkQ hIM
      have hAQ : IsSupersolvable K (A ⧸ I) := hA.quotient I
      have : FiniteDimensional K A := hA.finiteDimensional
      have hdimQ : Module.finrank K (A ⧸ I) + 1 = n := by
        have h := Submodule.finrank_quotient_add_finrank I.toSubmodule
        change Module.finrank K (A ⧸ I) + Module.finrank K I.toSubmodule = Module.finrank K A at h
        omega
      have hIH := ih (Module.finrank K (A ⧸ I)) (by omega) (A ⧸ I) hAQ rfl _ hM'
      have hmap_sub : (M.map I.mkQ).toSubmodule =
          M.toSubmodule.map I.toSubmodule.mkQ := by
        ext y
        simp only [NonUnitalSubalgebra.mem_toSubmodule, NonUnitalSubalgebra.mem_map,
          Submodule.mem_map]
        rfl
      let π : A →ₗ[K] (A ⧸ I) ⧸ (M.map I.mkQ).toSubmodule :=
        (M.map I.mkQ).toSubmodule.mkQ.comp I.toSubmodule.mkQ
      have hπ_surj : Function.Surjective π :=
        (Submodule.mkQ_surjective _).comp I.mkQ_surjective
      have hπ_ker : LinearMap.ker π = M.toSubmodule := by
        ext x
        simp only [π, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, hmap_sub, Submodule.mem_map]
        constructor
        · rintro ⟨m, hm, hmx⟩
          have hxm : x - m ∈ I := Ideal.mkQ_eq_zero_iff.mp <| by
            change I.toSubmodule.mkQ (x - m) = 0
            rw [map_sub, hmx, sub_self]
          simpa only [sub_add_cancel] using M.add_mem (hIM hxm) hm
        · intro hx
          exact ⟨x, hx, rfl⟩
      let e : (A ⧸ M.toSubmodule) ≃ₗ[K] ((A ⧸ I) ⧸ (M.map I.mkQ).toSubmodule) :=
        (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans (π.quotKerEquivOfSurjective hπ_surj)
      exact e.finrank_eq.trans hIH
    · let S₀ : Submodule K A := M.toSubmodule ⊔ I.toSubmodule
      have hmul : ∀ x y : A, x ∈ S₀ → y ∈ S₀ → x * y ∈ S₀ := by
        intro x y hx hy
        rcases Submodule.mem_sup.mp hx with ⟨m₁, hm₁, i₁, hi₁, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨m₂, hm₂, i₂, hi₂, rfl⟩
        rw [add_mul, mul_add, mul_add]
        exact Submodule.mem_sup.mpr ⟨m₁ * m₂, M.mul_mem hm₁ hm₂,
          m₁ * i₂ + (i₁ * m₂ + i₁ * i₂),
          I.add_mem (I.mul_mem_left m₁ hi₂)
            (I.add_mem (I.mul_mem_right hi₁ m₂) (I.mul_mem_right hi₁ i₂)),
          by simp [add_assoc]⟩
      let S : NonUnitalSubalgebra K A := S₀.toNonUnitalSubalgebra hmul
      have hlt : M < S := lt_of_le_of_ne (fun _ h ↦ Submodule.mem_sup_left h) fun heq ↦
        hIM fun _ hx ↦ heq ▸ Submodule.mem_sup_right hx
      have hStop : M.toSubmodule ⊔ I.toSubmodule = ⊤ :=
        congrArg NonUnitalSubalgebra.toSubmodule (hM.2 S hlt)
      have hdisj : M.toSubmodule ⊓ I.toSubmodule = ⊥ := by
        have hle : M.toSubmodule ⊓ I.toSubmodule ≤ I.toSubmodule := inf_le_right
        have hne : M.toSubmodule ⊓ I.toSubmodule ≠ I.toSubmodule := fun heq ↦
          hIM fun x hx ↦ (show x ∈ M.toSubmodule ⊓ I.toSubmodule from heq.symm ▸ hx).1
        have : FiniteDimensional K I.toSubmodule :=
          Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K I.toSubmodule)
        have hltI : M.toSubmodule ⊓ I.toSubmodule < I.toSubmodule := lt_of_le_of_ne hle hne
        have hrk : Module.finrank K (M.toSubmodule ⊓ I.toSubmodule : Submodule K A) < 1 := by
          rw [← hIdim]; exact Submodule.finrank_lt_finrank_of_lt hltI
        have hrk0 : Module.finrank K (M.toSubmodule ⊓ I.toSubmodule : Submodule K A) = 0 := by omega
        have : FiniteDimensional K (M.toSubmodule ⊓ I.toSubmodule : Submodule K A) :=
          finiteDimensional_of_le hle
        exact Submodule.finrank_eq_zero.mp hrk0
      have hcompl : IsCompl M.toSubmodule I.toSubmodule := IsCompl.of_eq hdisj hStop
      exact (Submodule.quotientEquivOfIsCompl M.toSubmodule I.toSubmodule hcompl).finrank_eq.trans
        hIdim

/-- **Barnes's Theorem 7**: in a supersolvable non-associative `K`-algebra, every maximal
subalgebra has codimension `1`. -/
theorem IsSupersolvable.codim_eq_one_of_isMaximal (h : IsSupersolvable K A)
    {M : NonUnitalSubalgebra K A} (hM : IsMaximalSubalgebra M) :
    Module.finrank K (A ⧸ M.toSubmodule) = 1 :=
  codim_eq_one_of_isMaximal_aux (Module.finrank K A) A h rfl M hM

/-- Finrank version of **Barnes's Theorem 7**: `Module.finrank K A = Module.finrank K M + 1`. -/
theorem IsSupersolvable.finrank_succ_eq_of_isMaximal (h : IsSupersolvable K A)
    {M : NonUnitalSubalgebra K A} (hM : IsMaximalSubalgebra M) :
    Module.finrank K A = Module.finrank K M.toSubmodule + 1 := by
  have : FiniteDimensional K A := h.finiteDimensional
  have hsum := Submodule.finrank_quotient_add_finrank M.toSubmodule
  rw [h.codim_eq_one_of_isMaximal hM] at hsum
  omega

end BarnesCodimOne

/-! ### 3. Abelian socle and one-dimensional abelian socle -/

section AbelianSocle

variable (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A two-sided ideal `I` is a minimal abelian ideal of `A` if it is abelian and an atom in
`Ideal K A`. -/
@[expose] def IsMinimalAbelianIdeal (I : Ideal K A) : Prop :=
  (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧ IsAtom I

/-- Unfolding characterization of `IsMinimalAbelianIdeal`. -/
theorem isMinimalAbelianIdeal_def (I : Ideal K A) :
    IsMinimalAbelianIdeal K I = ((∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧ IsAtom I) := rfl

variable (A) in
/-- The abelian socle `Asoc(A)`: the supremum of all minimal abelian ideals of `A`. -/
@[expose] def abelianSocle : Ideal K A := sSup {I : Ideal K A | IsMinimalAbelianIdeal K I}

/-- Unfolding characterization of `abelianSocle`. -/
theorem abelianSocle_def :
    abelianSocle K A = sSup {I : Ideal K A | IsMinimalAbelianIdeal K I} := rfl

variable (A) in
/-- The one-dimensional abelian socle `Asoc₁(A)`: the supremum of all one-dimensional abelian
ideals of `A`. -/
@[expose] def oneDimAbelianSocle : Ideal K A :=
  sSup {I : Ideal K A | (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧ Module.finrank K I.toSubmodule = 1}

/-- Unfolding characterization of `oneDimAbelianSocle`. -/
theorem oneDimAbelianSocle_def :
    oneDimAbelianSocle K A =
      sSup {I : Ideal K A |
        (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧ Module.finrank K I.toSubmodule = 1} := rfl

/-- Every one-dimensional ideal of `A` is an atom in `Ideal K A`. -/
theorem isAtom_of_finrank_eq_one {I : Ideal K A} (hdim : Module.finrank K I.toSubmodule = 1) :
    IsAtom I := by
  refine ⟨fun hbot ↦ ?_, fun J hJI ↦ ?_⟩
  · rw [hbot, Ideal.toSubmodule_bot, finrank_bot] at hdim
    omega
  · have : FiniteDimensional K I.toSubmodule :=
      Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K I.toSubmodule)
    have hlt : Module.finrank K J.toSubmodule < 1 := by
      rw [← hdim]
      exact Submodule.finrank_lt_finrank_of_lt (show J.toSubmodule < I.toSubmodule from hJI)
    have h0 : Module.finrank K J.toSubmodule = 0 := by omega
    have : FiniteDimensional K J.toSubmodule := finiteDimensional_of_le hJI.le
    exact Ideal.toSubmodule_injective (Submodule.finrank_eq_zero.mp h0)

/-- `oneDimAbelianSocle K A ≤ abelianSocle K A`. -/
theorem oneDimAbelianSocle_le_abelianSocle : oneDimAbelianSocle K A ≤ abelianSocle K A :=
  sSup_le fun _ ⟨hIab, hIdim⟩ ↦ le_sSup ⟨hIab, isAtom_of_finrank_eq_one K hIdim⟩

end AbelianSocle

section AbelianSocleProps

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- The abelian socle `abelianSocle K A` is an abelian ideal (`Asoc(A)² = 0`). -/
theorem isAbelian_abelianSocle [IsScalarTower K A A] [SMulCommClass K A A] :
    ∀ x ∈ abelianSocle K A, ∀ y ∈ abelianSocle K A, x * y = 0 := by
  have hMN : ∀ M : Ideal K A, IsMinimalAbelianIdeal K M →
      ∀ x ∈ M, ∀ N : Ideal K A, IsMinimalAbelianIdeal K N → ∀ y ∈ N, x * y = 0 := by
    intro M ⟨hMab, hMat⟩ x hx N ⟨_, hNat⟩ y hy
    by_cases hEq : M = N
    · subst hEq; exact hMab x hx y hy
    · have hbot : M ⊓ N = ⊥ := (hMat.disjoint_of_ne hNat hEq).eq_bot
      have hmem : x * y ∈ M ⊓ N := ⟨M.mul_mem_right hx y, N.mul_mem_left x hy⟩
      rw [hbot, Ideal.mem_bot] at hmem
      exact hmem
  have hM_soc : ∀ M : Ideal K A, IsMinimalAbelianIdeal K M →
      ∀ x ∈ M, ∀ y ∈ abelianSocle K A, x * y = 0 := by
    intro M hM x hx y hy
    have hle : (abelianSocle K A).toSubmodule ≤ LinearMap.ker (LinearMap.mulLeft K x) := by
      rw [abelianSocle_def, Ideal.toSubmodule_sSup]
      refine iSup₂_le fun N hN z hz ↦ ?_
      exact LinearMap.mem_ker.mpr (hMN M hM x hx N hN z hz)
    exact LinearMap.mem_ker.mp (hle hy)
  intro x hx y hy
  have hle : (abelianSocle K A).toSubmodule ≤ LinearMap.ker (LinearMap.mulRight K y) := by
    rw [abelianSocle_def, Ideal.toSubmodule_sSup]
    refine iSup₂_le fun M hM z hz ↦ ?_
    exact LinearMap.mem_ker.mpr (hM_soc M hM z hz y hy)
  exact LinearMap.mem_ker.mp (hle hx)

/-- `oneDimAbelianSocle K A` is an abelian ideal. -/
theorem isAbelian_oneDimAbelianSocle [IsScalarTower K A A] [SMulCommClass K A A] :
    ∀ x ∈ oneDimAbelianSocle K A, ∀ y ∈ oneDimAbelianSocle K A, x * y = 0 := fun _ hx _ hy ↦
  isAbelian_abelianSocle _ (oneDimAbelianSocle_le_abelianSocle K hx) _
    (oneDimAbelianSocle_le_abelianSocle K hy)

/-- In a finite-dimensional algebra, the supremum of any family of one-dimensional ideals is
`A`-supersolvable. -/
theorem isRelativeSupersolvable_sSup_oneDim [FiniteDimensional K A] (S : Set (Ideal K A))
    (hS : ∀ I ∈ S, Module.finrank K I.toSubmodule = 1) :
    IsRelativeSupersolvable K (sSup S) := by
  classical
  let T : Set (Finset (Ideal K A)) := {t | ↑t ⊆ S}
  let F : Set ℕ := (fun t : Finset (Ideal K A) ↦ Module.finrank K (t.sup id).toSubmodule) '' T
  have hFne : F.Nonempty := ⟨_, ∅, by simp [T], rfl⟩
  have hFbd : BddAbove F := ⟨Module.finrank K A, fun _ ⟨t, _, heq⟩ ↦
    heq ▸ Submodule.finrank_le (t.sup id).toSubmodule⟩
  obtain ⟨t₀, ht₀T, ht₀_rank⟩ := Nat.sSup_mem hFne hFbd
  have hsSup : sSup S = t₀.sup id := by
    refine le_antisymm (sSup_le fun I hIS ↦ ?_) (Finset.sup_le fun I hI ↦ le_sSup (ht₀T hI))
    by_contra hnot
    have ht' : insert I t₀ ∈ T := by
      intro J hJ
      rcases Finset.mem_insert.mp hJ with rfl | hJt
      · exact hIS
      · exact ht₀T hJt
    have hlt : (t₀.sup id).toSubmodule < (insert I t₀ |>.sup id).toSubmodule := by
      refine lt_of_le_of_ne ?_ fun heq ↦ hnot ?_
      · exact show t₀.sup id ≤ (insert I t₀).sup id from
          Finset.sup_le fun J hJ ↦ Finset.le_sup (f := id) (Finset.mem_insert_of_mem hJ)
      · have hI_mem : I ≤ (insert I t₀).sup id :=
          Finset.le_sup (f := id) (Finset.mem_insert_self I t₀)
        exact show I.toSubmodule ≤ (t₀.sup id).toSubmodule from heq ▸ hI_mem
    have hrank_lt : Module.finrank K (t₀.sup id).toSubmodule <
        Module.finrank K ((insert I t₀).sup id).toSubmodule :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hrank_le : Module.finrank K ((insert I t₀).sup id).toSubmodule ≤
        Module.finrank K (t₀.sup id).toSubmodule := by
      dsimp only at ht₀_rank
      rw [ht₀_rank]
      exact le_csSup hFbd ⟨insert I t₀, ht', rfl⟩
    omega
  rw [hsSup]
  exact IsRelativeSupersolvable.finset_sup t₀ id fun I hI ↦
    isRelativeSupersolvable_oneDim K (hS I (ht₀T hI))

/-- In a finite-dimensional algebra `A`, `oneDimAbelianSocle K A` is `A`-supersolvable. -/
theorem isRelativeSupersolvable_oneDimAbelianSocle [FiniteDimensional K A] :
    IsRelativeSupersolvable K (oneDimAbelianSocle K A) :=
  isRelativeSupersolvable_sSup_oneDim _ fun _ hI ↦ hI.2

/-- In a supersolvable algebra, `oneDimAbelianSocle K A = abelianSocle K A`. -/
theorem oneDimAbelianSocle_eq_abelianSocle_of_isSupersolvable (h : IsSupersolvable K A) :
    oneDimAbelianSocle K A = abelianSocle K A := by
  refine le_antisymm (oneDimAbelianSocle_le_abelianSocle K) (sSup_le fun M ⟨hMab, hMat⟩ ↦ ?_)
  obtain ⟨L, hLM, hLdim⟩ :=
    (h.isRelativeSupersolvable M).exists_oneDim_ideal hMat.1
  have hLne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.toSubmodule_bot, finrank_bot] at hLdim
    omega
  have hLeq : L = M := hMat.le_iff.mp hLM |>.resolve_left hLne
  rw [← hLeq]
  exact le_sSup ⟨fun x hx y hy ↦ hMab x (hLM hx) y (hLM hy), hLdim⟩

/-- For any `A`-supersolvable ideal `S` containing `oneDimAbelianSocle K A` in a finite-dimensional
algebra `A`, `S ⊓ abelianSocle K A = oneDimAbelianSocle K A`. -/
theorem inf_abelianSocle_eq_oneDimAbelianSocle_of_isRelativeSupersolvable [FiniteDimensional K A]
    [IsScalarTower K A A] [SMulCommClass K A A] {S : Ideal K A}
    (hS : IsRelativeSupersolvable K S) (h1 : oneDimAbelianSocle K A ≤ S) :
    S ⊓ abelianSocle K A = oneDimAbelianSocle K A := by
  refine le_antisymm ?_ (le_inf h1 (oneDimAbelianSocle_le_abelianSocle K))
  let K₀ : Ideal K A := S ⊓ abelianSocle K A
  let U : Ideal K A := K₀ ⊓ oneDimAbelianSocle K A
  let T : Set (Ideal K A) := {W | W ≤ abelianSocle K A ∧ U ⊓ W = ⊥}
  let F : Set ℕ := (fun W : Ideal K A ↦ Module.finrank K W.toSubmodule) '' T
  have hFne : F.Nonempty := ⟨_, ⊥, ⟨bot_le, inf_bot_eq U⟩, rfl⟩
  have hFbd : BddAbove F := ⟨Module.finrank K A, fun _ ⟨W, _, heq⟩ ↦
    heq ▸ Submodule.finrank_le W.toSubmodule⟩
  obtain ⟨W, ⟨hWsoc, hUW⟩, hWrank⟩ := Nat.sSup_mem hFne hFbd
  have hsup_soc : U ⊔ W = abelianSocle K A := by
    refine le_antisymm (sup_le (inf_le_left.trans inf_le_right) hWsoc) ?_
    by_contra hnot
    have hnot_all : ¬ ∀ M : Ideal K A, IsMinimalAbelianIdeal K M → M ≤ U ⊔ W := by
      intro hall; exact hnot (sSup_le hall)
    push Not at hnot_all
    obtain ⟨M, ⟨hMab, hMat⟩, hM_not⟩ := hnot_all
    have hM_disj : M ⊓ (U ⊔ W) = ⊥ :=
      (hMat.le_iff.mp inf_le_left).resolve_right fun heq ↦ hM_not (heq ▸ inf_le_right)
    have hUW' : U ⊓ (W ⊔ M) = ⊥ := by
      rw [← le_bot_iff]
      intro u ⟨huU, huWM⟩
      rcases Submodule.mem_sup.mp huWM with ⟨w, hwW, m, hmM, hu_eq⟩
      have hm_in : m ∈ M ⊓ (U ⊔ W) := by
        refine ⟨hmM, ?_⟩
        have hm_eq : m = u - w := eq_sub_of_add_eq' hu_eq
        rw [hm_eq]
        exact sub_mem ((le_sup_left : U ≤ U ⊔ W) huU) ((le_sup_right : W ≤ U ⊔ W) hwW)
      rw [hM_disj, Ideal.mem_bot] at hm_in
      have huw : u = w := by rw [← hu_eq, hm_in, add_zero]
      have hu_in : u ∈ U ⊓ W := ⟨huU, huw ▸ hwW⟩
      rw [hUW, Ideal.mem_bot] at hu_in
      exact Ideal.mem_bot.mpr hu_in
    have hWM_soc : W ⊔ M ≤ abelianSocle K A := sup_le hWsoc (le_sSup ⟨hMab, hMat⟩)
    have hW_lt : W.toSubmodule < (W ⊔ M).toSubmodule := by
      refine lt_of_le_of_ne (show W ≤ W ⊔ M from le_sup_left) fun heq ↦ hM_not ?_
      have hMW : M ≤ W := (show M ≤ W ⊔ M from le_sup_right).trans
        (show W ⊔ M ≤ W from heq.symm.le)
      exact hMW.trans (show W ≤ U ⊔ W from le_sup_right)
    have hrk_lt : Module.finrank K W.toSubmodule < Module.finrank K (W ⊔ M).toSubmodule :=
      Submodule.finrank_lt_finrank_of_lt hW_lt
    have hrk_le : Module.finrank K (W ⊔ M).toSubmodule ≤ Module.finrank K W.toSubmodule := by
      dsimp only at hWrank
      rw [hWrank]
      exact le_csSup hFbd ⟨W ⊔ M, ⟨hWM_soc, hUW'⟩, rfl⟩
    omega
  have hK'bot : K₀ ⊓ W = ⊥ := by
    by_contra hne
    have hK'rel : IsRelativeSupersolvable K (K₀ ⊓ W) :=
      hS.of_le (inf_le_left.trans inf_le_left)
    obtain ⟨L, hLK', hLdim⟩ := hK'rel.exists_oneDim_ideal hne
    have hLab : ∀ x ∈ L, ∀ y ∈ L, x * y = 0 := fun x hx y hy ↦
      isAbelian_abelianSocle x (hWsoc (hLK' hx).2) y (hWsoc (hLK' hy).2)
    have hL1 : L ≤ oneDimAbelianSocle K A := le_sSup ⟨hLab, hLdim⟩
    have hLU : L ≤ U := le_inf (hLK'.trans inf_le_left) hL1
    have hLbot : L ≤ ⊥ := hUW ▸ le_inf hLU (hLK'.trans inf_le_right)
    rw [le_bot_iff.mp hLbot, Ideal.toSubmodule_bot, finrank_bot] at hLdim
    omega
  intro x hxK₀
  have hx_uw : x ∈ U ⊔ W := hsup_soc ▸ hxK₀.2
  rcases Submodule.mem_sup.mp hx_uw with ⟨u, huU, w, hwW, hxw⟩
  have hwK₀ : w ∈ K₀ := by
    have hw_eq : w = x - u := eq_sub_of_add_eq' hxw
    rw [hw_eq]
    exact sub_mem hxK₀ huU.1
  have hw_bot : w ∈ (⊥ : Ideal K A) := hK'bot ▸ (⟨hwK₀, hwW⟩ : w ∈ K₀ ⊓ W)
  have hw0 : w = 0 := Ideal.mem_bot.mp hw_bot
  rw [← hxw, hw0, add_zero]
  exact huU.2

end AbelianSocleProps

/-! ### 4. Concrete witnesses over `ℚ` -/

section Witnesses

open EvolutionAlgebra

/-- The `2 × 2` matrix of `mathcal{E}_2(1, -1)`: `e₀² = e₀ + e₁`, `e₁² = -(e₀ + e₁)`. -/
@[expose] def alternatingPairMatrix (R : Type*) [One R] [Neg R] :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -1

@[simp, grind =] theorem alternatingPairMatrix_apply {R : Type*} [One R] [Neg R]
    (i j : Fin 2) : alternatingPairMatrix R i j = if i = 0 then 1 else -1 := rfl

private lemma alternatingPair_stdBasis_zero_mul (K : Type*) [Field K] :
    stdBasis (alternatingPairMatrix K) 0 * stdBasis (alternatingPairMatrix K) 0 =
      stdBasis (alternatingPairMatrix K) 0 + stdBasis (alternatingPairMatrix K) 1 := by
  funext j
  rw [stdBasis_mul_self]
  change (if (0 : Fin 2) = 0 then (1 : K) else -1) =
    stdBasis (alternatingPairMatrix K) 0 j + stdBasis (alternatingPairMatrix K) 1 j
  fin_cases j <;> simp

private lemma alternatingPair_stdBasis_one_mul (K : Type*) [Field K] :
    stdBasis (alternatingPairMatrix K) 1 * stdBasis (alternatingPairMatrix K) 1 =
      -(stdBasis (alternatingPairMatrix K) 0 + stdBasis (alternatingPairMatrix K) 1) := by
  funext j
  rw [stdBasis_mul_self]
  change (if (1 : Fin 2) = 0 then (1 : K) else -1) =
    -(stdBasis (alternatingPairMatrix K) 0 j + stdBasis (alternatingPairMatrix K) 1 j)
  fin_cases j <;> simp

/-- `OfMatrix (alternatingPairMatrix K)` is supersolvable over every field `K`. -/
theorem isSupersolvable_alternatingPair (K : Type*) [Field K] :
    IsSupersolvable K (OfMatrix (alternatingPairMatrix K)) := by
  rw [isSupersolvable_iff_isRelativeSupersolvable_top]
  let A := OfMatrix (alternatingPairMatrix K)
  let b := stdBasis (alternatingPairMatrix K)
  let v : A := b 0 + b 1
  have hv0 : v ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : A ↦ x 0) h0
    have hz : ((b 0 + b 1 : A) : Fin 2 → K) 0 = 0 := h0'
    simp [b, ofMatrix_add_apply, stdBasis_apply] at hz
  have hmul0 : b 0 * v = v := by
    rw [mul_add, isNaturalBasis_stdBasis _ 0 1 (by decide), add_zero]
    exact alternatingPair_stdBasis_zero_mul K
  have hmul1 : b 1 * v = -v := by
    rw [mul_add, isNaturalBasis_stdBasis _ 1 0 (by decide), zero_add]
    exact alternatingPair_stdBasis_one_mul K
  let I₀ : Submodule K A := Submodule.span K {v}
  have hI_ideal : IsTwoSidedIdealSubmodule K I₀ := by
    have hright : IsRightIdealSubmodule K I₀ := by
      rw [isRightIdealSubmodule_iff]
      intro x hx a
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      have ha : a = a 0 • b 0 + a 1 • b 1 := by
        funext j
        fin_cases j <;> simp [b, ofMatrix_add_apply, ofMatrix_smul_apply, stdBasis_apply]
      rw [ha, smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm, mul_comm v (b 0),
        mul_comm v (b 1), hmul0, hmul1]
      refine Submodule.smul_mem _ c (Submodule.add_mem _ ?_ ?_)
      · exact Submodule.smul_mem _ (a 0) (Submodule.subset_span (Set.mem_singleton v))
      · exact Submodule.smul_mem _ (a 1)
          (Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton v)))
    rw [isTwoSidedIdealSubmodule_iff]
    refine ⟨(isLeftIdealSubmodule_iff K I₀).mpr fun a x hx ↦ ?_, hright⟩
    rw [mul_comm]
    exact (isRightIdealSubmodule_iff K I₀).mp hright x hx a
  let I : Ideal K A := ⟨I₀, hI_ideal⟩
  have hIdim : Module.finrank K I.toSubmodule = 1 := finrank_span_singleton hv0
  have hAdim : Module.finrank K (⊤ : Ideal K A).toSubmodule = 2 := by
    rw [Ideal.toSubmodule_top, finrank_top, finrank_ofMatrix, Fintype.card_fin]
  have hfin : FiniteDimensional K (⊤ : Ideal K A).toSubmodule := by
    have : FiniteDimensional K A := Module.Finite.of_basis b
    exact (Submodule.topEquiv (R := K) (M := A)).symm.finiteDimensional
  refine ⟨hfin, 2, ![⊥, I, ⊤], rfl, rfl, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · change Module.finrank K (⊥ : Submodule K A) = 0; exact finrank_bot K A
    · exact hIdim
    · exact hAdim

/-- Over `ℚ`, `OfMatrix (alternatingPairMatrix ℚ)` is dually atomistic. -/
theorem isDuallyAtomistic_alternatingPair_rat :
    IsDuallyAtomistic ℚ (OfMatrix (alternatingPairMatrix ℚ)) := by
  let A := OfMatrix (alternatingPairMatrix ℚ)
  let b := stdBasis (alternatingPairMatrix ℚ)
  let u₀ : A := b 0 + b 1
  let u₁ : A := b 0 - b 1
  let M₀ : NonUnitalSubalgebra ℚ A :=
    (Submodule.span ℚ {u₀}).toNonUnitalSubalgebra fun {x y} hx hy ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨d, rfl⟩
      have hu0 : u₀ * u₀ = 0 := by
        funext j; change (u₀ * u₀) j = 0; rw [ofMatrix_mul_apply]
        fin_cases j <;> simp [Fin.sum_univ_two, u₀, b, ofMatrix_add_apply, stdBasis_apply]
      rw [smul_mul_assoc, mul_smul_comm, hu0, smul_zero, smul_zero]
      exact Submodule.zero_mem _
  let M₁ : NonUnitalSubalgebra ℚ A :=
    (Submodule.span ℚ {u₁}).toNonUnitalSubalgebra fun {x y} hx hy ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨d, rfl⟩
      have hu1 : u₁ * u₁ = 0 := by
        funext j; change (u₁ * u₁) j = 0; rw [ofMatrix_mul_apply]
        fin_cases j <;> simp [Fin.sum_univ_two, u₁, b, ofMatrix_sub_apply, stdBasis_apply]
      rw [smul_mul_assoc, mul_smul_comm, hu1, smul_zero, smul_zero]
      exact Submodule.zero_mem _
  have hAdim : Module.finrank ℚ A = 2 := by rw [finrank_ofMatrix, Fintype.card_fin]
  have hmax_of_dim1 : ∀ M : NonUnitalSubalgebra ℚ A, Module.finrank ℚ M.toSubmodule = 1 →
      IsMaximalSubalgebra M := by
    intro M hM1
    refine ⟨fun htop ↦ ?_, fun S hMS ↦ ?_⟩
    · have heq := congrArg (fun N : Submodule ℚ A ↦ Module.finrank ℚ N)
        (congrArg NonUnitalSubalgebra.toSubmodule htop)
      rw [NonUnitalAlgebra.top_toSubmodule, finrank_top, hAdim] at heq
      omega
    · have : FiniteDimensional ℚ A := Module.Finite.of_basis b
      have hlt : Module.finrank ℚ M.toSubmodule < Module.finrank ℚ S.toSubmodule :=
        Submodule.finrank_lt_finrank_of_lt (show M.toSubmodule < S.toSubmodule from hMS)
      have hle : Module.finrank ℚ S.toSubmodule ≤ Module.finrank ℚ A :=
        Submodule.finrank_le S.toSubmodule
      have hS2 : Module.finrank ℚ S.toSubmodule = Module.finrank ℚ A := by omega
      exact NonUnitalSubalgebra.toSubmodule_injective
        (Submodule.eq_top_of_finrank_eq hS2)
  have hM₀_dim : Module.finrank ℚ M₀.toSubmodule = 1 :=
    finrank_span_singleton fun h0 ↦ by
      have h0' := congrArg (fun x : A ↦ x 0) h0
      have hz : ((b 0 + b 1 : A) : Fin 2 → ℚ) 0 = 0 := h0'
      simp [b, ofMatrix_add_apply, stdBasis_apply] at hz
  have hM₁_dim : Module.finrank ℚ M₁.toSubmodule = 1 :=
    finrank_span_singleton fun h0 ↦ by
      have h0' := congrArg (fun x : A ↦ x 0) h0
      have hz : ((b 0 - b 1 : A) : Fin 2 → ℚ) 0 = 0 := h0'
      simp [b, ofMatrix_sub_apply, stdBasis_apply] at hz
  have hM₀_max : IsMaximalSubalgebra M₀ := hmax_of_dim1 M₀ hM₀_dim
  have hM₁_max : IsMaximalSubalgebra M₁ := hmax_of_dim1 M₁ hM₁_dim
  have hM_inf : M₀ ⊓ M₁ = ⊥ := by
    rw [← le_bot_iff]
    intro x ⟨hx0, hx1⟩
    rcases Submodule.mem_span_singleton.mp hx0 with ⟨c, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨d, hd⟩
    have h0 := congrArg (fun z : A ↦ z 0) hd
    have h1 := congrArg (fun z : A ↦ z 1) hd
    change d * ((b 0) 0 - (b 1) 0) = c * ((b 0) 0 + (b 1) 0) at h0
    change d * ((b 0) 1 - (b 1) 1) = c * ((b 0) 1 + (b 1) 1) at h1
    simp [b] at h0 h1
    have hc : c = 0 := by linarith
    subst hc
    rw [zero_smul]
    exact NonUnitalAlgebra.mem_bot.mpr rfl
  intro U hU
  have : FiniteDimensional ℚ A := Module.Finite.of_basis b
  have hU_lt : U.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hU (NonUnitalSubalgebra.toSubmodule_injective
      (htop.trans NonUnitalAlgebra.top_toSubmodule.symm))
  have hU_rank : Module.finrank ℚ U.toSubmodule < 2 := by
    have := Submodule.finrank_lt_finrank_of_lt hU_lt
    rwa [finrank_top, hAdim] at this
  rcases Nat.lt_or_eq_of_le (by omega : Module.finrank ℚ U.toSubmodule ≤ 1) with h0 | h1
  · have hU0 : Module.finrank ℚ U.toSubmodule = 0 := by omega
    have hUsub : U.toSubmodule = (⊥ : Submodule ℚ A) := Submodule.finrank_eq_zero.mp hU0
    have hUbot : U = ⊥ := NonUnitalSubalgebra.toSubmodule_injective <| by
      ext x
      rw [hUsub]
      simp [NonUnitalAlgebra.mem_bot]
    refine ⟨{M₀, M₁}, ?_, ?_⟩
    · rintro M (rfl | rfl) <;> assumption
    · rw [hUbot, sInf_pair, hM_inf]
  · exact ⟨{U}, fun M hM ↦ hM ▸ hmax_of_dim1 U h1, sInf_singleton.symm⟩

/-- Over `ℚ`, `OfMatrix (alternatingPairMatrix ℚ)` is `φ`-free. -/
theorem isPhiFree_alternatingPair_rat :
    IsPhiFree ℚ (OfMatrix (alternatingPairMatrix ℚ)) :=
  have : Nontrivial (OfMatrix (alternatingPairMatrix ℚ)) := ⟨⟨0, stdBasis _ 0, fun h ↦ by
    have h0' := congrArg (fun x : OfMatrix (alternatingPairMatrix ℚ) ↦ x 0) h
    have hz : (0 : ℚ) = (stdBasis (alternatingPairMatrix ℚ) 0 : Fin 2 → ℚ) 0 := h0'
    simp [stdBasis_apply] at hz⟩⟩
  isDuallyAtomistic_alternatingPair_rat.isPhiFree

/-- On `OfMatrix (nilpotentPathMatrix 2 ℚ)`, `frattiniSubalgebra` coincides with `squareSubmodule`.
-/
theorem frattiniSubalgebra_nilpotentPath_fin2_rat :
    (frattiniSubalgebra ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ))).toSubmodule =
      squareSubmodule ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ)) :=
  frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent isNilpotent_ofMatrix_nilpotentPath_fin2_rat

/-- `OfMatrix (nilpotentPathMatrix 2 ℚ)` is nilpotent and not `φ`-free. -/
theorem not_isPhiFree_nilpotentPath_fin2_rat :
    ¬ IsPhiFree ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ)) := by
  rw [isPhiFree_iff, frattiniIdeal_eq_squareIdeal_of_isNilpotent
    isNilpotent_ofMatrix_nilpotentPath_fin2_rat]
  intro hbot
  have hmem : stdBasis (nilpotentPathMatrix 2 ℚ) 1 ∈
      squareIdeal ℚ (OfMatrix (nilpotentPathMatrix 2 ℚ)) := by
    have hsq : stdBasis (nilpotentPathMatrix 2 ℚ) 0 * stdBasis (nilpotentPathMatrix 2 ℚ) 0 =
        stdBasis (nilpotentPathMatrix 2 ℚ) 1 := funext fun j ↦ by
      rw [stdBasis_mul_self, nilpotentPathMatrix_apply, stdBasis_apply]
      fin_cases j <;> simp
    rw [← hsq, mem_squareIdeal_iff]
    exact mul_mem_squareSubmodule _ _
  rw [hbot, Ideal.mem_bot] at hmem
  exact (stdBasis (nilpotentPathMatrix 2 ℚ)).ne_zero 1 hmem

end Witnesses

end NonAssocAlgebra
