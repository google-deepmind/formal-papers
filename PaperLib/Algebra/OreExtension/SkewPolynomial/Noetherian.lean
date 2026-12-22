module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.Algebra.OreExtension.SkewPolynomial

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Skew Hilbert Basis Theorem and Iterated Ore Extensions

This module (`PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian`) develops the left-ideal
filtration, Noetherian permanence, and iterated-tower theory of Ore extensions
`TauCeti.OreExtension σ δ` (`R[X; σ, δ]`) and pure-twist skew polynomial rings `SkewPolynomial R`:

1. **Leading-coefficient and twisted leading left ideals** (`PaperLib.OreExtension.leadingIdeal`,
   `PaperLib.OreExtension.normLeadingIdeal`): for any left ideal `I` of `R[X; σ, δ]` and `n : ℕ`,
   `leadingIdeal I n` collects the degree-`n` coefficients of polynomials in `I` of natural degree
   at most `n`, while `normLeadingIdeal I n` pulls `leadingIdeal I n` back along `σ^[n]`. Left
   multiplication by `X` maps `leadingIdeal I n` into `leadingIdeal I (n + 1)` via `σ`, making
   `n ↦ normLeadingIdeal I n` monotone without any injectivity or surjectivity hypothesis on `σ`.
   Over a ring `R`, comparable left ideals `I ≤ J` with identical leading ideals coincide
   (`PaperLib.OreExtension.eq_of_le_of_forall_leadingIdeal_eq`).
2. **Automatic bijectivity and the Skew Hilbert Basis Theorem**
   (`PaperLib.RingHom.bijective_of_surjective_of_isNoetherianRing`,
   `PaperLib.OreExtension.isNoetherianRing`, `PaperLib.SkewPolynomial.isNoetherianRing`): every
   surjective ring endomorphism of a left Noetherian ring is bijective via stabilization of
   `{x : R | f^[n] x = 0}`. When `R` is left Noetherian and `σ` is surjective, `R[X; σ, δ]` is
   left Noetherian for every `σ`-derivation `δ`, and `SkewPolynomial R` is left Noetherian for
   every surjective twist `SkewPolynomial.φ`.
3. **Iterated Ore extensions and permanence** (`PaperLib.OreExtension.IsIteratedOreExtension`,
   `PaperLib.OreExtension.IsIteratedOreExt`, `PaperLib.OreExtension.IsIteratedInjOreExtension`,
   `PaperLib.OreExtension.IsIteratedSurjOreExtension`): inductive `Prop` predicates for finite
   towers of Ore extensions up to `k`-algebra isomorphism, establishing injective coefficient
   embeddings along arbitrary towers, permanence of `NoZeroDivisors` and `IsDomain` along
   injective-twist towers, and simultaneous permanence of `IsNoetherianRing` and `IsDomain` along
   surjective-twist towers over left Noetherian domains.
4. **Concrete non-vacuity and non-tautology witnesses**: a noncommutative 2-step iterated surjective
   Ore extension `ℤ[X][Y; X ↦ -X]` over `ℤ` that is both a domain and left Noetherian, contrasted
   with the non-Noetherian Ore extension `(MvPolynomial ℕ ℚ)[X; id, 0]`, a surjective non-bijective
   endomorphism on `MvPolynomial ℕ ℚ`, and `[Nontrivial]` non-membership witnesses.

## Main declarations

- `PaperLib.OreExtension.leadingIdeal`, `PaperLib.OreExtension.normLeadingIdeal`: degree-`n` leading
  and `σ^[n]`-normalized leading left ideals of `I : Ideal (OreExtension σ δ)`.
- `PaperLib.OreExtension.map_mem_leadingIdeal_succ`, `PaperLib.OreExtension.normLeadingIdeal_mono`,
  `PaperLib.OreExtension.eq_of_le_of_forall_leadingIdeal_eq`: shift inclusion, monotonicity, and
  left-ideal rigidity.
- `PaperLib.RingHom.bijective_of_surjective_of_isNoetherianRing`: surjective endomorphisms of left
  Noetherian rings are bijective.
- `PaperLib.OreExtension.isNoetherianRing`,
  `PaperLib.OreExtension.isNoetherianRing_iff_of_surjective`,
  `PaperLib.SkewPolynomial.isNoetherianRing`: the Skew Hilbert Basis Theorem.
- `PaperLib.OreExtension.IsIteratedOreExtension`, `PaperLib.OreExtension.IsIteratedOreExt`,
  `PaperLib.OreExtension.IsIteratedInjOreExtension`,
  `PaperLib.OreExtension.IsIteratedSurjOreExtension`: iterated Ore extension predicates and their
  permanence theorems (`noZeroDivisors`, `isDomain`, `isNoetherianRing`,
  `toIsIteratedInjOreExtension`).
- `PaperLib.OreExtension.intSignTwist`,
  `PaperLib.OreExtension.not_isNoetherianRing_oreExtension_mvPolynomial`: `[Nontrivial]` witnesses.

## References

* Per Bäck, Patrik Lundström, Johan Öinert, Johan Richter, *Ore extensions of abelian groups
  with operators*, arXiv:2410.16761 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Leading-coefficient and twisted leading left ideals -/

namespace PaperLib.OreExtension

open TauCeti TauCeti.OreExtension

section LeadingIdealSemiring

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- The left ideal of `R` consisting of degree-`n` left coefficients of Ore polynomials in `I` of
natural degree at most `n`. -/
def leadingIdeal (I : Ideal (OreExtension σ δ)) (n : ℕ) : Ideal R where
  carrier := {a : R | ∃ p ∈ I, p.natDegree ≤ n ∧ p.coeff n = a}
  zero_mem' := ⟨0, I.zero_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨p, hpI, hpn, rfl⟩ ⟨q, hqI, hqn, rfl⟩
    exact ⟨p + q, I.add_mem hpI hqI, (natDegree_add_le p q).trans (max_le hpn hqn),
      coeff_add p q n⟩
  smul_mem' r := by
    rintro a ⟨p, hpI, hpn, rfl⟩
    refine ⟨C r * p, I.mul_mem_left (C r) hpI, ?_, coeff_C_mul r p n⟩
    exact (natDegree_mul_le (C r) p).trans (by simp [hpn])

/-- Explicit carrier description of `leadingIdeal I n`. -/
theorem leadingIdeal_def (I : Ideal (OreExtension σ δ)) (n : ℕ) :
    (leadingIdeal I n : Set R) = {a : R | ∃ p ∈ I, p.natDegree ≤ n ∧ p.coeff n = a} := (rfl)

/-- An element `a : R` belongs to `leadingIdeal I n` if and only if it is the degree-`n`
coefficient of some polynomial in `I` of natural degree at most `n`. -/
@[grind =]
theorem mem_leadingIdeal_iff {I : Ideal (OreExtension σ δ)} {n : ℕ} {a : R} :
    a ∈ leadingIdeal I n ↔ ∃ p ∈ I, p.natDegree ≤ n ∧ p.coeff n = a := Iff.rfl

/-- In degree `0`, an element `a : R` lies in `leadingIdeal I 0` if and only if `C a ∈ I`. -/
theorem mem_leadingIdeal_zero_iff {I : Ideal (OreExtension σ δ)} {a : R} :
    a ∈ leadingIdeal I 0 ↔ C a ∈ I := by
  rw [mem_leadingIdeal_iff]
  refine ⟨?_, fun hC ↦ ⟨C a, hC, by simp, by simp⟩⟩
  rintro ⟨p, hpI, hp0, rfl⟩
  have hpC : C (p.coeff 0) = p := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp only [coeff_C, hi, ↓reduceIte]
      exact (coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hp0 (Nat.pos_of_ne_zero hi))).symm
  exact hpC.symm ▸ hpI

/-- `leadingIdeal` is monotone in the left ideal `I` at every fixed degree `n`. -/
theorem leadingIdeal_mono_ideal {I J : Ideal (OreExtension σ δ)} (hIJ : I ≤ J) (n : ℕ) :
    leadingIdeal I n ≤ leadingIdeal J n := by
  rintro a ⟨p, hpI, hpn, rfl⟩; exact ⟨p, hIJ hpI, hpn, rfl⟩

/-- The degree-`n` leading left ideal of `⊥` is `⊥`. -/
@[simp]
theorem leadingIdeal_bot (n : ℕ) : leadingIdeal (⊥ : Ideal (OreExtension σ δ)) n = ⊥ := by
  ext a
  simp only [mem_leadingIdeal_iff, Submodule.mem_bot]
  exact ⟨by rintro ⟨p, rfl, -, rfl⟩; exact coeff_zero n,
    by rintro rfl; exact ⟨0, rfl, by simp, coeff_zero n⟩⟩

/-- The degree-`n` leading left ideal of `⊤` is `⊤`. -/
@[simp]
theorem leadingIdeal_top (n : ℕ) : leadingIdeal (⊤ : Ideal (OreExtension σ δ)) n = ⊤ := by
  ext a
  simp only [mem_leadingIdeal_iff, Submodule.mem_top, true_and, iff_true]
  exact ⟨monomial n a, natDegree_monomial_le n a, by simp⟩

/-- Applying `σ` maps `leadingIdeal I n` into `leadingIdeal I (n + 1)` via left multiplication by
the Ore variable `X`. -/
theorem map_mem_leadingIdeal_succ {I : Ideal (OreExtension σ δ)} {n : ℕ} {a : R}
    (ha : a ∈ leadingIdeal I n) : σ a ∈ leadingIdeal I (n + 1) := by
  rcases ha with ⟨p, hpI, hpn, rfl⟩
  refine ⟨X * p, I.mul_mem_left X hpI, (natDegree_X_mul_le p).trans (Nat.add_le_add_right hpn 1),
    ?_⟩
  rw [coeff_X_mul_succ, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hpn), map_zero, add_zero]

/-- Iterating `σ` `m` times maps `leadingIdeal I n` into `leadingIdeal I (n + m)`. -/
theorem iterate_map_mem_leadingIdeal_add {I : Ideal (OreExtension σ δ)} {n : ℕ} (m : ℕ) {a : R}
    (ha : a ∈ leadingIdeal I n) : (σ : R → R)^[m] a ∈ leadingIdeal I (n + m) := by
  induction m with
  | zero => simpa using ha
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact map_mem_leadingIdeal_succ ih

/-- The `n`-th twisted (normalized) leading left ideal `{a : R | σ^[n] a ∈ leadingIdeal I n}` of a
left ideal `I` of `OreExtension σ δ`. -/
def normLeadingIdeal (I : Ideal (OreExtension σ δ)) (n : ℕ) : Ideal R where
  carrier := {a : R | (σ : R → R)^[n] a ∈ leadingIdeal I n}
  zero_mem' := by
    change (σ : R → R)^[n] 0 ∈ leadingIdeal I n
    rw [iterate_map_zero]; exact (leadingIdeal I n).zero_mem
  add_mem' {a b} ha hb := by
    change (σ : R → R)^[n] (a + b) ∈ leadingIdeal I n
    rw [iterate_map_add]; exact (leadingIdeal I n).add_mem ha hb
  smul_mem' r {a} ha := by
    change (σ : R → R)^[n] (r • a) ∈ leadingIdeal I n
    rw [smul_eq_mul, iterate_map_mul]; exact (leadingIdeal I n).mul_mem_left ((σ : R → R)^[n] r) ha

/-- Explicit carrier description of `normLeadingIdeal I n`. -/
theorem normLeadingIdeal_def (I : Ideal (OreExtension σ δ)) (n : ℕ) :
    (normLeadingIdeal I n : Set R) = {a : R | (σ : R → R)^[n] a ∈ leadingIdeal I n} := (rfl)

/-- Membership in `normLeadingIdeal I n` holds if and only if `σ^[n] a ∈ leadingIdeal I n`. -/
@[simp, grind =]
theorem mem_normLeadingIdeal_iff {I : Ideal (OreExtension σ δ)} {n : ℕ} {a : R} :
    a ∈ normLeadingIdeal I n ↔ (σ : R → R)^[n] a ∈ leadingIdeal I n := Iff.rfl

/-- At degree `0`, `normLeadingIdeal I 0` coincides with `leadingIdeal I 0`. -/
@[simp]
theorem normLeadingIdeal_zero (I : Ideal (OreExtension σ δ)) :
    normLeadingIdeal I 0 = leadingIdeal I 0 := by ext a; simp

/-- The degree-`n` normalized leading left ideal of `⊤` is `⊤`. -/
@[simp]
theorem normLeadingIdeal_top (n : ℕ) :
    normLeadingIdeal (⊤ : Ideal (OreExtension σ δ)) n = ⊤ := by ext a; simp

/-- `normLeadingIdeal` is monotone in the left ideal `I : Ideal (OreExtension σ δ)`. -/
theorem normLeadingIdeal_mono_ideal {I J : Ideal (OreExtension σ δ)} (hIJ : I ≤ J) (n : ℕ) :
    normLeadingIdeal I n ≤ normLeadingIdeal J n :=
  fun _ ha ↦ leadingIdeal_mono_ideal hIJ n ha

/-- Each `normLeadingIdeal I n` is contained in `normLeadingIdeal I (n + 1)`. -/
theorem normLeadingIdeal_mono_succ (I : Ideal (OreExtension σ δ)) (n : ℕ) :
    normLeadingIdeal I n ≤ normLeadingIdeal I (n + 1) := by
  intro a ha
  rw [mem_normLeadingIdeal_iff, Function.iterate_succ_apply']
  exact map_mem_leadingIdeal_succ ha

/-- For every left ideal `I` of `OreExtension σ δ`, `n ↦ normLeadingIdeal I n` is monotone. -/
theorem normLeadingIdeal_mono (I : Ideal (OreExtension σ δ)) : Monotone (normLeadingIdeal I) :=
  monotone_nat_of_le_succ (normLeadingIdeal_mono_succ I)

end LeadingIdealSemiring

section LeadingIdealRing

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Over a ring `R`, if `I ≤ J` are left ideals of `OreExtension σ δ` whose leading left ideals
agree in every degree, then `I = J`. No hypothesis on `σ` or `δ` is required. -/
theorem eq_of_le_of_forall_leadingIdeal_eq {I J : Ideal (OreExtension σ δ)} (hIJ : I ≤ J)
    (hlead : ∀ n, leadingIdeal I n = leadingIdeal J n) : I = J := by
  refine le_antisymm hIJ ?_
  suffices hdeg : ∀ n (p : OreExtension σ δ), p ∈ J → p.natDegree ≤ n → p ∈ I from
    fun p hpJ ↦ hdeg p.natDegree p hpJ le_rfl
  intro n
  induction n with
  | zero =>
    intro p hpJ hp0
    have hcoeff : p.coeff 0 ∈ leadingIdeal I 0 := by rw [hlead 0]; exact ⟨p, hpJ, hp0, rfl⟩
    have hpC : C (p.coeff 0) = p := by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · simp only [coeff_C, hi, ↓reduceIte]
        exact (coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hp0 (Nat.pos_of_ne_zero hi))).symm
    exact hpC ▸ mem_leadingIdeal_zero_iff.mp hcoeff
  | succ n ih =>
    intro p hpJ hpn
    have hcoeff : p.coeff (n + 1) ∈ leadingIdeal I (n + 1) := by
      rw [hlead (n + 1)]; exact ⟨p, hpJ, hpn, rfl⟩
    rcases hcoeff with ⟨q, hqI, hqn, hqp⟩
    have hsubJ : p - q ∈ J := J.sub_mem hpJ (hIJ hqI)
    have hsub_deg : (p - q).natDegree ≤ n := by
      refine natDegree_le_iff.mpr fun i hi ↦ ?_
      rw [coeff_sub]
      rcases eq_or_ne i (n + 1) with rfl | hne
      · rw [hqp, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hpn (by omega)),
          coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hqn (by omega)), sub_self]
    simpa only [sub_add_cancel] using I.add_mem (ih (p - q) hsubJ hsub_deg) hqI

end LeadingIdealRing

end PaperLib.OreExtension

/-! ### 2. Automatic bijectivity on left Noetherian rings and the Skew Hilbert Basis Theorem -/

namespace PaperLib.RingHom

section NoetherianEndomorphism

variable {R : Type*} [Ring R] [IsNoetherianRing R]

/-- Every surjective ring endomorphism of a left Noetherian ring is bijective, proved via
stabilization of the ascending chain of left ideals `{x : R | f^[n] x = 0}`. -/
theorem bijective_of_surjective_of_isNoetherianRing {f : R →+* R} (hf : Function.Surjective f) :
    Function.Bijective f := by
  let iterKer : ℕ → Ideal R := fun n ↦
    { carrier := {x : R | (f : R → R)^[n] x = 0}
      zero_mem' := iterate_map_zero f n
      add_mem' := fun {x y} hx hy ↦ by
        change (f : R → R)^[n] (x + y) = 0; rw [iterate_map_add, hx, hy, add_zero]
      smul_mem' := fun r {x} hx ↦ by
        change (f : R → R)^[n] (r • x) = 0; rw [smul_eq_mul, iterate_map_mul, hx, mul_zero] }
  have hmono : Monotone iterKer := monotone_nat_of_le_succ fun n x hx ↦ by
    change (f : R → R)^[n + 1] x = 0
    have hx' : (f : R → R)^[n] x = 0 := hx
    rw [Function.iterate_succ_apply', hx', map_zero]
  obtain ⟨N, hN⟩ :=
    monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) ⟨iterKer, hmono⟩
  refine ⟨(injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_, hf⟩
  obtain ⟨y, rfl⟩ := (hf.iterate N) x
  have hy_succ : y ∈ iterKer (N + 1) := by
    change (f : R → R)^[N + 1] y = 0; rw [Function.iterate_succ_apply', hx]
  have hstab : iterKer N = iterKer (N + 1) := hN (N + 1) (Nat.le_succ N)
  rwa [← hstab] at hy_succ

/-- On a left Noetherian ring, a ring endomorphism is bijective if and only if it is surjective. -/
theorem bijective_iff_surjective_of_isNoetherianRing {f : R →+* R} :
    Function.Bijective f ↔ Function.Surjective f :=
  ⟨Function.Bijective.surjective, bijective_of_surjective_of_isNoetherianRing⟩

end NoetherianEndomorphism

/-- Sharpness witness for `PaperLib.RingHom.bijective_of_surjective_of_isNoetherianRing`: on the
non-Noetherian ring `MvPolynomial ℕ ℚ`, the backward variable shift sending `X 0 ↦ 0` and
`X (n + 1) ↦ X n` is a surjective ring endomorphism that is not bijective. -/
theorem exists_surjective_not_bijective_mvPolynomial :
    ∃ f : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ,
      Function.Surjective f ∧ ¬ Function.Bijective f := by
  let shiftFun : ℕ → MvPolynomial ℕ ℚ
    | 0 => 0
    | n + 1 => MvPolynomial.X n
  let shiftAlg : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := MvPolynomial.aeval shiftFun
  refine ⟨shiftAlg.toRingHom, fun p ↦ ⟨MvPolynomial.rename Nat.succ p, ?_⟩, fun hbij ↦ ?_⟩
  · change shiftAlg (MvPolynomial.rename Nat.succ p) = p
    rw [MvPolynomial.aeval_rename]
    have hcomp : shiftFun ∘ Nat.succ = MvPolynomial.X := funext fun _ ↦ rfl
    rw [hcomp]; exact MvPolynomial.aeval_X_left_apply p
  · have hzero : shiftAlg.toRingHom (MvPolynomial.X 0) = shiftAlg.toRingHom 0 := by
      change MvPolynomial.aeval shiftFun (MvPolynomial.X 0) = 0; simp [shiftFun]
    have heval := congrArg (MvPolynomial.eval (fun _ : ℕ ↦ (1 : ℚ))) (hbij.injective hzero)
    simp only [MvPolynomial.eval_X, map_zero] at heval
    exact one_ne_zero heval

end PaperLib.RingHom

namespace PaperLib.OreExtension

open TauCeti TauCeti.OreExtension

section HilbertBasis

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- **Skew Hilbert Basis Theorem**: if `R` is a left Noetherian ring and `σ : R →ₐ[k] R` is
surjective, then `OreExtension σ δ` is left Noetherian for every `σ`-derivation `δ`. -/
theorem isNoetherianRing [IsNoetherianRing R] {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
    (hσ : Function.Surjective σ) : IsNoetherianRing (OreExtension σ δ) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  classical
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    ⟨normLeadingIdeal I, normLeadingIdeal_mono I⟩
  have hfg : ∀ m, (leadingIdeal I m).FG := fun m ↦ Ideal.fg_of_isNoetherianRing (leadingIdeal I m)
  let A : ℕ → Finset R := fun m ↦ (hfg m).choose
  have hA : ∀ m, Submodule.span R (A m : Set R) = leadingIdeal I m := fun m ↦ (hfg m).choose_spec
  have hAm_mem : ∀ m {a}, a ∈ A m → a ∈ leadingIdeal I m := fun m {a} ha ↦ by
    rw [← hA m]; exact Submodule.subset_span ha
  let S : Finset (OreExtension σ δ) :=
    (Finset.range (N + 1)).biUnion fun m ↦ (A m).attach.image fun x ↦ (hAm_mem m x.property).choose
  let J : Ideal (OreExtension σ δ) := Submodule.span (OreExtension σ δ) (S : Set (OreExtension σ δ))
  have hJI : J ≤ I := by
    refine Submodule.span_le.mpr ?_
    rintro p hpS
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hpS) with ⟨m, -, hpA⟩
    rcases Finset.mem_image.mp hpA with ⟨x, -, rfl⟩
    exact (hAm_mem m x.property).choose_spec.1
  have hlead_le : ∀ m ≤ N, leadingIdeal I m ≤ leadingIdeal J m := by
    intro m hm
    rw [← hA m]
    refine Submodule.span_le.mpr fun a ha ↦ ?_
    have hspec := (hAm_mem m ha).choose_spec
    have hpS : (hAm_mem m ha).choose ∈ S :=
      Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
        Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩
    exact ⟨(hAm_mem m ha).choose, Submodule.subset_span hpS, hspec.2.1, hspec.2.2⟩
  refine ⟨S, eq_of_le_of_forall_leadingIdeal_eq hJI fun n ↦ ?_⟩
  refine le_antisymm (leadingIdeal_mono_ideal hJI n) ?_
  rcases le_or_gt n N with hnN | hNn
  · exact hlead_le n hnN
  · intro b hbI
    obtain ⟨a, rfl⟩ := (hσ.iterate n) b
    have hstab : normLeadingIdeal I N = normLeadingIdeal I n := hN n hNn.le
    have ha_normN : a ∈ normLeadingIdeal I N := by rw [hstab, mem_normLeadingIdeal_iff]; exact hbI
    have hN_memJ : (σ : R → R)^[N] a ∈ leadingIdeal J N :=
      hlead_le N le_rfl (mem_normLeadingIdeal_iff.mp ha_normN)
    have hshift := iterate_map_mem_leadingIdeal_add (n - N) hN_memJ
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hNn.le,
      Nat.add_sub_of_le hNn.le] at hshift

/-- Evaluation at `X = 0` on a pure-twist Ore extension `OreExtension τ 0` is a surjective ring
homomorphism onto `S`, so left Noetherianity descends from `OreExtension τ 0` to `S`. -/
theorem isNoetherianRing_of_oreExtension_zero {S : Type*} [Semiring S] [Algebra k S]
    (τ : S →ₐ[k] S) [IsNoetherianRing (OreExtension τ 0)] : IsNoetherianRing S := by
  let evalZero : OreExtension τ 0 →+* S := lift (_root_.RingHom.id S) 0 fun a ↦ by simp
  exact isNoetherianRing_of_surjective (OreExtension τ 0) S evalZero fun a ↦
    ⟨C a, by simp [evalZero]⟩

/-- For a surjective algebra endomorphism `σ : R →ₐ[k] R`, the pure-twist Ore extension
`OreExtension σ 0` is left Noetherian if and only if `R` is left Noetherian. -/
theorem isNoetherianRing_iff_of_surjective {σ : R →ₐ[k] R} (hσ : Function.Surjective σ) :
    IsNoetherianRing (OreExtension σ 0) ↔ IsNoetherianRing R :=
  ⟨fun h ↦ let : IsNoetherianRing (OreExtension σ 0) := h; isNoetherianRing_of_oreExtension_zero σ,
    fun h ↦ let : IsNoetherianRing R := h; isNoetherianRing hσ⟩

end HilbertBasis

end PaperLib.OreExtension

namespace PaperLib.SkewPolynomial

/-- **Skew Hilbert Basis Theorem for `SkewPolynomial`**: if `R` is a left Noetherian ring and the
twist endomorphism `SkewPolynomial.φ` is surjective, then `SkewPolynomial R` is left Noetherian. -/
theorem isNoetherianRing {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    [IsNoetherianRing R] (hφ : Function.Surjective (_root_.SkewPolynomial.φ (R := R))) :
    IsNoetherianRing (_root_.SkewPolynomial R) := by
  let σ : R →ₐ[ℤ] R := (_root_.SkewPolynomial.φ (R := R)).toIntAlgHom
  have hσ_surj : Function.Surjective σ := hφ
  let : IsNoetherianRing (TauCeti.OreExtension σ 0) :=
    PaperLib.OreExtension.isNoetherianRing hσ_surj
  exact isNoetherianRing_of_ringEquiv (TauCeti.OreExtension σ 0)
    (TauCeti.OreExtension.skewPolynomialEquiv (σ := σ) fun _ ↦ rfl)

end PaperLib.SkewPolynomial

/-! ### 3. Iterated Ore extensions and permanence theorems -/

namespace PaperLib.OreExtension

open TauCeti TauCeti.OreExtension

universe u v

/-- `IsIteratedOreExtension k A n B` expresses that the `k`-algebra `B` is obtained from `A` by an
`n`-step tower of Ore extensions inside `Type u`, up to `k`-algebra isomorphism. -/
inductive IsIteratedOreExtension (k : Type v) [CommSemiring k]
    (A : Type u) [Semiring A] [Algebra k A] :
    ℕ → (B : Type u) → [Semiring B] → [Algebra k B] → Prop where
  /-- A `0`-step iterated Ore extension is a `k`-algebra isomorphism with `A`. -/
  | zero {B : Type u} [Semiring B] [Algebra k B] (e : A ≃ₐ[k] B) :
      IsIteratedOreExtension k A 0 B
  /-- Adjoining `OreExtension σ δ` to an `n`-step tower `R`, up to `k`-algebra isomorphism. -/
  | succ {n : ℕ} {R : Type u} [Semiring R] [Algebra k R]
      (σ : R →ₐ[k] R) (δ : SigmaDerivation σ)
      {B : Type u} [Semiring B] [Algebra k B]
      (hR : IsIteratedOreExtension k A n R) (e : OreExtension σ δ ≃ₐ[k] B) :
      IsIteratedOreExtension k A (n + 1) B

/-- Unindexed finite-length iterated Ore extension predicate: `B` is an `n`-step iterated Ore
extension of `A` over `k` for some `n : ℕ`. -/
def IsIteratedOreExt (k : Type v) [CommSemiring k]
    (A : Type u) [Semiring A] [Algebra k A] (B : Type u) [Semiring B] [Algebra k B] : Prop :=
  ∃ n : ℕ, IsIteratedOreExtension k A n B

/-- `IsIteratedInjOreExtension k A n B` expresses that `B` is obtained from `A` by an `n`-step
tower of Ore extensions whose twisting algebra endomorphisms `σ` are all injective. -/
inductive IsIteratedInjOreExtension (k : Type v) [CommSemiring k]
    (A : Type u) [Semiring A] [Algebra k A] :
    ℕ → (B : Type u) → [Semiring B] → [Algebra k B] → Prop where
  /-- A `0`-step injective iterated Ore extension is a `k`-algebra isomorphism with `A`. -/
  | zero {B : Type u} [Semiring B] [Algebra k B] (e : A ≃ₐ[k] B) :
      IsIteratedInjOreExtension k A 0 B
  /-- Adjoining `OreExtension σ δ` with injective `σ` to an `n`-step injective tower `R`. -/
  | succ {n : ℕ} {R : Type u} [Semiring R] [Algebra k R]
      (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (hσ : Function.Injective σ)
      {B : Type u} [Semiring B] [Algebra k B]
      (hR : IsIteratedInjOreExtension k A n R) (e : OreExtension σ δ ≃ₐ[k] B) :
      IsIteratedInjOreExtension k A (n + 1) B

/-- `IsIteratedSurjOreExtension k A n B` expresses that the ring `k`-algebra `B` is obtained from
`A` by an `n`-step tower of Ore extensions over ring `k`-algebras whose twisting endomorphisms `σ`
are all surjective. -/
inductive IsIteratedSurjOreExtension (k : Type v) [CommSemiring k]
    (A : Type u) [Ring A] [Algebra k A] :
    ℕ → (B : Type u) → [Ring B] → [Algebra k B] → Prop where
  /-- A `0`-step surjective iterated Ore extension is a `k`-algebra isomorphism with `A`. -/
  | zero {B : Type u} [Ring B] [Algebra k B] (e : A ≃ₐ[k] B) :
      IsIteratedSurjOreExtension k A 0 B
  /-- Adjoining `OreExtension σ δ` with surjective `σ` over a ring `R` to an `n`-step tower. -/
  | succ {n : ℕ} {R : Type u} [Ring R] [Algebra k R]
      (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (hσ : Function.Surjective σ)
      {B : Type u} [Ring B] [Algebra k B]
      (hR : IsIteratedSurjOreExtension k A n R) (e : OreExtension σ δ ≃ₐ[k] B) :
      IsIteratedSurjOreExtension k A (n + 1) B

section IteratedSemiring

variable {k : Type v} [CommSemiring k]
  {A B C : Type u} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B] [Semiring C] [Algebra k C]

/-- A `k`-algebra `B` is a `0`-step iterated Ore extension of `A` if and only if there exists a
`k`-algebra isomorphism `A ≃ₐ[k] B`. -/
@[simp, grind =]
theorem isIteratedOreExtension_zero_iff :
    IsIteratedOreExtension k A 0 B ↔ Nonempty (A ≃ₐ[k] B) :=
  ⟨fun h ↦ by cases h with | zero e => exact ⟨e⟩, fun ⟨e⟩ ↦ .zero e⟩

/-- Unfolding characterization of `(n + 1)`-step iterated Ore extensions. -/
theorem isIteratedOreExtension_succ_iff {n : ℕ} :
    IsIteratedOreExtension k A (n + 1) B ↔
      ∃ (R : Type u) (_ : Semiring R) (_ : Algebra k R)
        (σ : R →ₐ[k] R) (δ : SigmaDerivation σ),
        IsIteratedOreExtension k A n R ∧ Nonempty (OreExtension σ δ ≃ₐ[k] B) :=
  ⟨fun h ↦ by cases h with | succ σ δ hR e => exact ⟨_, _, _, σ, δ, hR, ⟨e⟩⟩,
    fun ⟨_, _, _, σ, δ, hR, ⟨e⟩⟩ ↦ .succ σ δ hR e⟩

/-- Every `k`-algebra is a `0`-step iterated Ore extension of itself. -/
theorem IsIteratedOreExtension.refl : IsIteratedOreExtension k A 0 A := .zero AlgEquiv.refl

/-- Every single Ore extension `OreExtension σ δ` is a `1`-step iterated Ore extension of `A`. -/
theorem IsIteratedOreExtension.single (σ : A →ₐ[k] A) (δ : SigmaDerivation σ) :
    IsIteratedOreExtension k A 1 (OreExtension σ δ) := .succ σ δ .refl AlgEquiv.refl

/-- Postcomposing with a `k`-algebra isomorphism preserves `IsIteratedOreExtension`. -/
theorem IsIteratedOreExtension.trans_algEquiv {n : ℕ} (h : IsIteratedOreExtension k A n B)
    (e : B ≃ₐ[k] C) : IsIteratedOreExtension k A n C := by
  cases h with
  | zero e₀ => exact .zero (e₀.trans e)
  | succ σ δ hR e₀ => exact .succ σ δ hR (e₀.trans e)

/-- Concatenating `m`-step and `n`-step iterated Ore extensions yields an `(m + n)`-step tower. -/
theorem IsIteratedOreExtension.trans {m n : ℕ} (h₁ : IsIteratedOreExtension k A m B)
    (h₂ : IsIteratedOreExtension k B n C) : IsIteratedOreExtension k A (m + n) C := by
  induction h₂ with
  | zero e => exact h₁.trans_algEquiv e
  | succ σ δ _ e ih => exact .succ σ δ ih e

/-- Every `n`-step iterated Ore extension admits an injective `k`-algebra homomorphism `A →ₐ[k] B`
without any hypothesis on the intermediate twists or derivations. -/
theorem IsIteratedOreExtension.exists_algHom_injective {n : ℕ}
    (h : IsIteratedOreExtension k A n B) : ∃ f : A →ₐ[k] B, Function.Injective f := by
  induction h with
  | zero e => exact ⟨e.toAlgHom, e.injective⟩
  | succ σ δ _ e ih =>
    rcases ih with ⟨f, hf⟩
    refine ⟨e.toAlgHom.comp ((CAlgHom (σ := σ) (δ := δ)).comp f), fun a₁ a₂ ha ↦ hf ?_⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      CAlgHom_eq_C, CAlgHom_eq_C] at ha
    have hC : C (σ := σ) (δ := δ) (f a₁) = C (f a₂) := e.injective ha
    exact (CRingHom_injective (σ := σ) (δ := δ)) (by simpa only [CRingHom_eq_C] using hC)

/-- Nontriviality propagates from the base algebra `A` to any iterated Ore extension `B`. -/
theorem IsIteratedOreExtension.nontrivial [Nontrivial A] {n : ℕ}
    (h : IsIteratedOreExtension k A n B) : Nontrivial B := by
  obtain ⟨_, hf⟩ := h.exists_algHom_injective; exact hf.nontrivial

/-- Definitional unfolding of `IsIteratedOreExt`. -/
theorem isIteratedOreExt_def :
    IsIteratedOreExt k A B = ∃ n : ℕ, IsIteratedOreExtension k A n B := (rfl)

/-- `B` is a finite-length iterated Ore extension of `A` over `k` if and only if it is an `n`-step
iterated Ore extension for some `n : ℕ`. -/
@[grind =]
theorem isIteratedOreExt_iff :
    IsIteratedOreExt k A B ↔ ∃ n : ℕ, IsIteratedOreExtension k A n B := Iff.rfl

/-- An `n`-step iterated Ore extension satisfies `IsIteratedOreExt`. -/
theorem IsIteratedOreExtension.isIteratedOreExt {n : ℕ} (h : IsIteratedOreExtension k A n B) :
    IsIteratedOreExt k A B := ⟨n, h⟩

/-- `IsIteratedOreExt` is reflexive. -/
theorem IsIteratedOreExt.refl : IsIteratedOreExt k A A := ⟨0, .refl⟩

/-- Every single Ore extension satisfies `IsIteratedOreExt`. -/
theorem IsIteratedOreExt.single (σ : A →ₐ[k] A) (δ : SigmaDerivation σ) :
    IsIteratedOreExt k A (OreExtension σ δ) := ⟨1, .single σ δ⟩

/-- `IsIteratedOreExt` is stable under `k`-algebra isomorphism on the target. -/
theorem IsIteratedOreExt.trans_algEquiv (h : IsIteratedOreExt k A B) (e : B ≃ₐ[k] C) :
    IsIteratedOreExt k A C := by rcases h with ⟨n, hn⟩; exact ⟨n, hn.trans_algEquiv e⟩

/-- `IsIteratedOreExt` is transitive across finite towers. -/
theorem IsIteratedOreExt.trans (h₁ : IsIteratedOreExt k A B) (h₂ : IsIteratedOreExt k B C) :
    IsIteratedOreExt k A C := by
  rcases h₁ with ⟨m, hm⟩; rcases h₂ with ⟨n, hn⟩; exact ⟨m + n, hm.trans hn⟩

/-- Every finite-length iterated Ore extension admits an injective `k`-algebra map `A →ₐ[k] B`. -/
theorem IsIteratedOreExt.exists_algHom_injective (h : IsIteratedOreExt k A B) :
    ∃ f : A →ₐ[k] B, Function.Injective f := by
  rcases h with ⟨_, hn⟩; exact hn.exists_algHom_injective

/-- A `k`-algebra `B` is a `0`-step injective iterated Ore extension of `A` if and only if there
exists a `k`-algebra isomorphism `A ≃ₐ[k] B`. -/
@[simp, grind =]
theorem isIteratedInjOreExtension_zero_iff :
    IsIteratedInjOreExtension k A 0 B ↔ Nonempty (A ≃ₐ[k] B) :=
  ⟨fun h ↦ by cases h with | zero e => exact ⟨e⟩, fun ⟨e⟩ ↦ .zero e⟩

/-- Unfolding characterization of `(n + 1)`-step injective iterated Ore extensions. -/
theorem isIteratedInjOreExtension_succ_iff {n : ℕ} :
    IsIteratedInjOreExtension k A (n + 1) B ↔
      ∃ (R : Type u) (_ : Semiring R) (_ : Algebra k R)
        (σ : R →ₐ[k] R) (δ : SigmaDerivation σ),
        Function.Injective σ ∧ IsIteratedInjOreExtension k A n R ∧
          Nonempty (OreExtension σ δ ≃ₐ[k] B) :=
  ⟨fun h ↦ by cases h with | succ σ δ hσ hR e => exact ⟨_, _, _, σ, δ, hσ, hR, ⟨e⟩⟩,
    fun ⟨_, _, _, σ, δ, hσ, hR, ⟨e⟩⟩ ↦ .succ σ δ hσ hR e⟩

/-- Forgetting twist injectivity turns `IsIteratedInjOreExtension` into `IsIteratedOreExtension`. -/
theorem IsIteratedInjOreExtension.toIsIteratedOreExtension {n : ℕ}
    (h : IsIteratedInjOreExtension k A n B) : IsIteratedOreExtension k A n B := by
  induction h with
  | zero e => exact .zero e
  | succ σ δ _ _ e ih => exact .succ σ δ ih e

/-- Every `k`-algebra is a `0`-step injective iterated Ore extension of itself. -/
theorem IsIteratedInjOreExtension.refl : IsIteratedInjOreExtension k A 0 A := .zero AlgEquiv.refl

/-- A single Ore extension with injective twist `σ` is a `1`-step injective iterated Ore
extension. -/
theorem IsIteratedInjOreExtension.single (σ : A →ₐ[k] A) (δ : SigmaDerivation σ)
    (hσ : Function.Injective σ) : IsIteratedInjOreExtension k A 1 (OreExtension σ δ) :=
  .succ σ δ hσ .refl AlgEquiv.refl

/-- Postcomposing with a `k`-algebra isomorphism preserves `IsIteratedInjOreExtension`. -/
theorem IsIteratedInjOreExtension.trans_algEquiv {n : ℕ}
    (h : IsIteratedInjOreExtension k A n B) (e : B ≃ₐ[k] C) :
    IsIteratedInjOreExtension k A n C := by
  cases h with
  | zero e₀ => exact .zero (e₀.trans e)
  | succ σ δ hσ hR e₀ => exact .succ σ δ hσ hR (e₀.trans e)

/-- Concatenating two injective iterated Ore extensions yields an `(m + n)`-step tower. -/
theorem IsIteratedInjOreExtension.trans {m n : ℕ}
    (h₁ : IsIteratedInjOreExtension k A m B) (h₂ : IsIteratedInjOreExtension k B n C) :
    IsIteratedInjOreExtension k A (m + n) C := by
  induction h₂ with
  | zero e => exact h₁.trans_algEquiv e
  | succ σ δ hσ _ e ih => exact .succ σ δ hσ ih e

/-- Every injective iterated Ore extension admits an injective `k`-algebra map `A →ₐ[k] B`. -/
theorem IsIteratedInjOreExtension.exists_algHom_injective {n : ℕ}
    (h : IsIteratedInjOreExtension k A n B) : ∃ f : A →ₐ[k] B, Function.Injective f :=
  h.toIsIteratedOreExtension.exists_algHom_injective

/-- Absence of zero divisors propagates along any iterated Ore extension with injective twists. -/
theorem IsIteratedInjOreExtension.noZeroDivisors [NoZeroDivisors A] {n : ℕ}
    (h : IsIteratedInjOreExtension k A n B) : NoZeroDivisors B := by
  induction h with
  | zero e =>
    exact Function.Injective.noZeroDivisors e.symm e.symm.injective (map_zero _) (map_mul _)
  | succ σ δ hσ _ e ih =>
    let : NoZeroDivisors _ := ih
    let : NoZeroDivisors (OreExtension σ δ) := TauCeti.OreExtension.noZeroDivisors hσ
    exact Function.Injective.noZeroDivisors e.symm e.symm.injective (map_zero _) (map_mul _)

/-- If `A` is a domain and `D` is a ring obtained from `A` by an iterated Ore extension with
injective twists, then `D` is a domain. -/
theorem IsIteratedInjOreExtension.isDomain {D : Type u} [Ring D] [Algebra k D] [IsDomain A] {n : ℕ}
    (h : IsIteratedInjOreExtension k A n D) : IsDomain D := by
  let : NoZeroDivisors D := h.noZeroDivisors
  let : Nontrivial D := h.toIsIteratedOreExtension.nontrivial
  exact NoZeroDivisors.to_isDomain D

end IteratedSemiring

section IteratedRing

variable {k : Type v} [CommSemiring k]
  {A B C : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]

/-- A ring `k`-algebra `B` is a `0`-step surjective iterated Ore extension of `A` if and only if
there exists a `k`-algebra isomorphism `A ≃ₐ[k] B`. -/
@[simp, grind =]
theorem isIteratedSurjOreExtension_zero_iff :
    IsIteratedSurjOreExtension k A 0 B ↔ Nonempty (A ≃ₐ[k] B) :=
  ⟨fun h ↦ by cases h with | zero e => exact ⟨e⟩, fun ⟨e⟩ ↦ .zero e⟩

/-- Unfolding characterization of `(n + 1)`-step surjective iterated Ore extensions over rings. -/
theorem isIteratedSurjOreExtension_succ_iff {n : ℕ} :
    IsIteratedSurjOreExtension k A (n + 1) B ↔
      ∃ (R : Type u) (_ : Ring R) (_ : Algebra k R)
        (σ : R →ₐ[k] R) (δ : SigmaDerivation σ),
        Function.Surjective σ ∧ IsIteratedSurjOreExtension k A n R ∧
          Nonempty (OreExtension σ δ ≃ₐ[k] B) :=
  ⟨fun h ↦ by cases h with | succ σ δ hσ hR e => exact ⟨_, _, _, σ, δ, hσ, hR, ⟨e⟩⟩,
    fun ⟨_, _, _, σ, δ, hσ, hR, ⟨e⟩⟩ ↦ .succ σ δ hσ hR e⟩

/-- Forgetting twist surjectivity gives `IsIteratedOreExtension`. -/
theorem IsIteratedSurjOreExtension.toIsIteratedOreExtension {n : ℕ}
    (h : IsIteratedSurjOreExtension k A n B) : IsIteratedOreExtension k A n B := by
  induction h with
  | zero e => exact .zero e
  | succ σ δ _ _ e ih => exact .succ σ δ ih e

/-- Every ring `k`-algebra is a `0`-step surjective iterated Ore extension of itself. -/
theorem IsIteratedSurjOreExtension.refl : IsIteratedSurjOreExtension k A 0 A := .zero AlgEquiv.refl

/-- A single Ore extension over a ring `A` with surjective twist `σ` is a `1`-step surjective
iterated Ore extension. -/
theorem IsIteratedSurjOreExtension.single (σ : A →ₐ[k] A) (δ : SigmaDerivation σ)
    (hσ : Function.Surjective σ) : IsIteratedSurjOreExtension k A 1 (OreExtension σ δ) :=
  .succ σ δ hσ .refl AlgEquiv.refl

/-- Postcomposing with a `k`-algebra isomorphism preserves `IsIteratedSurjOreExtension`. -/
theorem IsIteratedSurjOreExtension.trans_algEquiv {n : ℕ}
    (h : IsIteratedSurjOreExtension k A n B) (e : B ≃ₐ[k] C) :
    IsIteratedSurjOreExtension k A n C := by
  cases h with
  | zero e₀ => exact .zero (e₀.trans e)
  | succ σ δ hσ hR e₀ => exact .succ σ δ hσ hR (e₀.trans e)

/-- Concatenating two surjective iterated Ore extensions yields an `(m + n)`-step tower. -/
theorem IsIteratedSurjOreExtension.trans {m n : ℕ}
    (h₁ : IsIteratedSurjOreExtension k A m B) (h₂ : IsIteratedSurjOreExtension k B n C) :
    IsIteratedSurjOreExtension k A (m + n) C := by
  induction h₂ with
  | zero e => exact h₁.trans_algEquiv e
  | succ σ δ hσ _ e ih => exact .succ σ δ hσ ih e

/-- Every surjective iterated Ore extension admits an injective `k`-algebra map `A →ₐ[k] B`. -/
theorem IsIteratedSurjOreExtension.exists_algHom_injective {n : ℕ}
    (h : IsIteratedSurjOreExtension k A n B) : ∃ f : A →ₐ[k] B, Function.Injective f :=
  h.toIsIteratedOreExtension.exists_algHom_injective

/-- **Iterated Skew Hilbert Basis Theorem**: left Noetherianity propagates along any finite tower of
Ore extensions with surjective twists. -/
theorem IsIteratedSurjOreExtension.isNoetherianRing [IsNoetherianRing A] {n : ℕ}
    (h : IsIteratedSurjOreExtension k A n B) : IsNoetherianRing B := by
  induction h with
  | zero e => exact isNoetherianRing_of_ringEquiv A e.toRingEquiv
  | succ σ δ hσ _ e ih =>
    let : IsNoetherianRing _ := ih
    let : IsNoetherianRing (OreExtension σ δ) := PaperLib.OreExtension.isNoetherianRing hσ
    exact isNoetherianRing_of_ringEquiv (OreExtension σ δ) e.toRingEquiv

/-- Over a left Noetherian base ring `A`, every surjective iterated Ore extension is automatically
an injective iterated Ore extension: at each stage the intermediate ring is left Noetherian by
`IsIteratedSurjOreExtension.isNoetherianRing`, so its surjective twist endomorphism is bijective by
`PaperLib.RingHom.bijective_of_surjective_of_isNoetherianRing`. -/
theorem IsIteratedSurjOreExtension.toIsIteratedInjOreExtension [IsNoetherianRing A] {n : ℕ}
    (h : IsIteratedSurjOreExtension k A n B) : IsIteratedInjOreExtension k A n B := by
  induction h with
  | zero e => exact .zero e
  | succ σ δ hσ hR e ih =>
    let : IsNoetherianRing _ := hR.isNoetherianRing
    have hbij : Function.Bijective σ.toRingHom :=
      PaperLib.RingHom.bijective_of_surjective_of_isNoetherianRing (f := σ.toRingHom) hσ
    exact .succ σ δ hbij.injective ih e

/-- Over a left Noetherian ring without zero divisors, every surjective iterated Ore extension has
no zero divisors. -/
theorem IsIteratedSurjOreExtension.noZeroDivisors [NoZeroDivisors A] [IsNoetherianRing A] {n : ℕ}
    (h : IsIteratedSurjOreExtension k A n B) : NoZeroDivisors B :=
  h.toIsIteratedInjOreExtension.noZeroDivisors

/-- **Domain permanence for surjective iterated Ore extensions**: every surjective iterated Ore
extension of a left Noetherian domain `A` is a domain. -/
theorem IsIteratedSurjOreExtension.isDomain [IsDomain A] [IsNoetherianRing A] {n : ℕ}
    (h : IsIteratedSurjOreExtension k A n B) : IsDomain B :=
  h.toIsIteratedInjOreExtension.isDomain

end IteratedRing

/-! ### 4. Concrete `[Nontrivial]` non-vacuity and non-tautology witnesses -/

section Witnesses

/-- The Ore commutation relation allowing `X ↦ -X` on `OreExtension (AlgHom.id ℤ ℤ) 0`. -/
theorem intSignTwist_rel (a : ℤ) :
    (-X : OreExtension (AlgHom.id ℤ ℤ) 0) * CAlgHom a =
      CAlgHom (AlgHom.id ℤ ℤ a) * (-X) + CAlgHom ((0 : SigmaDerivation (AlgHom.id ℤ ℤ)) a) := by
  rw [CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C, AlgHom.id_apply, SigmaDerivation.coe_zero,
    Pi.zero_apply, map_zero, add_zero, neg_mul, mul_neg, X_mul_C, AlgHom.id_apply,
    SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]

/-- The involutive `ℤ`-algebra automorphism `X ↦ -X` on `OreExtension (AlgHom.id ℤ ℤ) 0`, used to
build the noncommutative 2-step iterated Ore extension `ℤ[X][Y; X ↦ -X]`. -/
noncomputable def intSignTwist :
    OreExtension (AlgHom.id ℤ ℤ) 0 →ₐ[ℤ] OreExtension (AlgHom.id ℤ ℤ) 0 :=
  liftAlgHom CAlgHom (-X) intSignTwist_rel

/-- Definitional unfolding of `intSignTwist`. -/
theorem intSignTwist_def : intSignTwist = liftAlgHom CAlgHom (-X) intSignTwist_rel := (rfl)

/-- `intSignTwist` fixes every constant Ore polynomial `C a`. -/
@[simp, grind =]
theorem intSignTwist_C (a : ℤ) : intSignTwist (C a) = C a := by
  rw [intSignTwist_def, liftAlgHom_C, CAlgHom_eq_C]

/-- `intSignTwist` negates the Ore indeterminate `X`. -/
@[simp, grind =]
theorem intSignTwist_X : intSignTwist X = -X := by rw [intSignTwist_def, liftAlgHom_X]

/-- `intSignTwist` is an involution on `OreExtension (AlgHom.id ℤ ℤ) 0`. -/
theorem intSignTwist_involutive : Function.Involutive intSignTwist := by
  have hcomp : intSignTwist.comp intSignTwist = AlgHom.id ℤ _ :=
    algHom_ext (fun a ↦ by simp) (by simp)
  exact fun p ↦ DFunLike.congr_fun hcomp p

/-- `intSignTwist` is surjective, since it is involutive. -/
theorem intSignTwist_surjective : Function.Surjective intSignTwist :=
  intSignTwist_involutive.surjective

/-- Concrete positive non-vacuity witness over `ℤ`: the 2-step iterated Ore extension
`OreExtension intSignTwist 0` (`ℤ[X][Y; X ↦ -X]`) satisfies `IsIteratedSurjOreExtension ℤ ℤ 2`, is
both a domain and a left Noetherian ring, and is genuinely noncommutative. -/
private theorem isIteratedSurjOreExtension_intSignTwist_witness :
    IsIteratedSurjOreExtension ℤ ℤ 2 (OreExtension intSignTwist 0) ∧
      IsDomain (OreExtension intSignTwist 0) ∧
      IsNoetherianRing (OreExtension intSignTwist 0) ∧
      ∃ p q : OreExtension intSignTwist 0, p * q ≠ q * p := by
  have h1 : IsIteratedSurjOreExtension ℤ ℤ 1 (OreExtension (AlgHom.id ℤ ℤ) 0) :=
    .single (AlgHom.id ℤ ℤ) 0 Function.surjective_id
  have h2 : IsIteratedSurjOreExtension ℤ ℤ 2 (OreExtension intSignTwist 0) :=
    h1.trans (.single intSignTwist 0 intSignTwist_surjective)
  refine ⟨h2, h2.isDomain, h2.isNoetherianRing, X, C X, ?_⟩
  rw [X_mul_C, intSignTwist_X, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
  intro hcomm
  have h1c : coeff (C (-X : OreExtension (AlgHom.id ℤ ℤ) 0) *
      (X : OreExtension intSignTwist 0)) 1 = -X := by
    simpa only [pow_one, coeff_monomial, ↓reduceIte] using
      congrArg (fun r ↦ coeff r 1) (C_mul_X_pow_eq_monomial (σ := intSignTwist) (δ := 0) (-X) 1)
  have h2c : coeff (C (X : OreExtension (AlgHom.id ℤ ℤ) 0) *
      (X : OreExtension intSignTwist 0)) 1 = X := by
    simpa only [pow_one, coeff_monomial, ↓reduceIte] using
      congrArg (fun r ↦ coeff r 1) (C_mul_X_pow_eq_monomial (σ := intSignTwist) (δ := 0) X 1)
  have heq : (-X : OreExtension (AlgHom.id ℤ ℤ) 0) = X := by rw [← h1c, hcomm, h2c]
  have hcoeff0 := congrArg (fun s ↦ coeff s 1) heq
  simp only [coeff_neg, coeff_X, ↓reduceIte] at hcoeff0
  omega

/-- Concrete negative non-tautology witness over `ℚ`: the Ore extension of the non-Noetherian
infinite-variable polynomial ring `MvPolynomial ℕ ℚ` by the identity twist is not left
Noetherian. -/
theorem not_isNoetherianRing_oreExtension_mvPolynomial :
    ¬ IsNoetherianRing (OreExtension (AlgHom.id ℚ (MvPolynomial ℕ ℚ)) 0) := by
  intro hnoeth
  let : IsNoetherianRing (OreExtension (AlgHom.id ℚ (MvPolynomial ℕ ℚ)) 0) := hnoeth
  exact MvPolynomial.not_isNoetherianRing ℕ ℚ
    (isNoetherianRing_of_oreExtension_zero (AlgHom.id ℚ (MvPolynomial ℕ ℚ)))

/-- Non-tautology witness for `IsIteratedOreExt` on `[Nontrivial]` `ℚ`-algebras: `ℚ` is not an
iterated Ore extension of `MvPolynomial ℕ ℚ`. -/
theorem not_isIteratedOreExt_mvPolynomial_rat :
    ¬ IsIteratedOreExt ℚ (MvPolynomial ℕ ℚ) ℚ := by
  intro h
  obtain ⟨f, hf⟩ := h.exists_algHom_injective
  let q : ℚ := f (MvPolynomial.X 0)
  have hmap : f (MvPolynomial.X 0 - MvPolynomial.C q) = 0 := by simp [q]
  have hzero : MvPolynomial.X (R := ℚ) 0 - MvPolynomial.C q = 0 :=
    hf (hmap.trans (map_zero f).symm)
  have heval := congrArg (MvPolynomial.eval (fun _ : ℕ ↦ q + 1)) hzero
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at heval
  linarith

/-- Non-tautology witness for `IsIteratedInjOreExtension` and `IsIteratedSurjOreExtension` on the
nontrivial Noetherian ring `ℤ × ℤ`: for every `n : ℕ`, `ℤ × ℤ` is neither an injective nor a
surjective iterated Ore extension of `ℤ`. -/
theorem not_isIteratedInj_or_surj_int_prod (n : ℕ) :
    ¬ IsIteratedInjOreExtension ℤ ℤ n (ℤ × ℤ) ∧
      ¬ IsIteratedSurjOreExtension ℤ ℤ n (ℤ × ℤ) := by
  have hnot_dom : ¬ IsDomain (ℤ × ℤ) := by
    intro hdom
    let : IsDomain (ℤ × ℤ) := hdom
    have hmul : ((1 : ℤ), (0 : ℤ)) * ((0 : ℤ), (1 : ℤ)) = 0 := by ext <;> simp
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)
  exact ⟨fun hinj ↦ hnot_dom hinj.isDomain, fun hsurj ↦ hnot_dom hsurj.isDomain⟩

end Witnesses

end PaperLib.OreExtension
