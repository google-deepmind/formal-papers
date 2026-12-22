module

public import TauCeti.RingTheory.WordSeries.Basic
public import PaperLib.Combinatorics.Words.Standardization
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Basic
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

/-!
# Noncommutative Power Series Extensions, Product Topology, and Abelianization

This module equips the canonical formal noncommutative power series carrier `TauCeti.WordSeries`
with prefix–suffix cut Cauchy convolution lemmas, a scoped product topology, the bounded-degree
subalgebra, the embedding of noncommutative symmetric functions, and abelianization onto
multivariate formal power series under standard Lean axioms:

1. **Prefix–suffix Cauchy convolution bridges (`TauCeti.WordSeries`)**:
   Expresses `TauCeti.WordSeries.coeff w (f * g)` over `Fin (w.toList.length + 1)` via
   `FreeMonoid.sum_mulAntidiagonal`, and records noncommutativity `X_mul_X_ne`.
2. **Scoped product topology and monomial `HasSum` expansion (`WordQuasisymmetric.PiTopology`)**:
   Defines the scoped product topology `instTopologicalSpaceWordSeries` induced from
   `FreeMonoid σ → R`, with `T2Space`, continuity of `coeff`, `IsTopologicalSemiring`,
   `IsTopologicalRing`, and `hasSum_monomials_self`.
3. **Bounded-degree subalgebra, `NSym` embedding, and abelianization (`WordQuasisymmetric`)**:
   Constructs `bddSubalgebra`, the injective `R`-algebra embedding `nsymToPowerSeries` landing in
   `bddSubalgebra ℕ+ R`, the finite Parikh fibers `wordsWithAbelianVector`, and the continuous
   surjective abelianization `R`-algebra homomorphism `abelianize R` onto `MvPowerSeries ℕ+ R`
   (together with a non-injectivity witness over `[Nontrivial R]`).

## References

- Jean Berstel and Christophe Reutenauer, *Noncommutative Rational Series with Applications*,
  Cambridge University Press, 2011.
- Christophe Reutenauer, *Free Lie Algebras*, Oxford University Press, 1993.
- Israel M. Gelfand et al., *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348.
* Darij Grinberg, *Dual immaculate creation operators and a dendriform algebra structure on the
  quasisymmetric functions*, arXiv:1410.0079 (2014) (source licensed under CC0 1.0).

## Main declarations

- `TauCeti.WordSeries.coeff_mul_eq_sum_fin`, `TauCeti.WordSeries.coeff_mul_ofList`,
  `TauCeti.WordSeries.X_mul_X_ne`.
- `WordQuasisymmetric.PiTopology.instTopologicalSpaceWordSeries`,
  `WordQuasisymmetric.PiTopology.instT2SpaceWordSeries`,
  `WordQuasisymmetric.PiTopology.instIsTopologicalSemiringWordSeries`,
  `WordQuasisymmetric.PiTopology.instIsTopologicalRingWordSeries`,
  `WordQuasisymmetric.PiTopology.hasSum_monomials_self`.
- `WordQuasisymmetric.bddSubalgebra`, `WordQuasisymmetric.nsymToPowerSeries`,
  `WordQuasisymmetric.nsymToPowerSeries_injective`,
  `WordQuasisymmetric.nsymToPowerSeries_mem_bddSubalgebra`,
  `WordQuasisymmetric.wordsWithAbelianVector`, `WordQuasisymmetric.abelianize`,
  `WordQuasisymmetric.continuous_abelianize`, `WordQuasisymmetric.abelianize_surjective`,
  `WordQuasisymmetric.coeff_abelianize_eq_zero_of_length_bound`,
  `WordQuasisymmetric.abelianize_X_mul_eq`, `WordQuasisymmetric.abelianize_not_injective`.
-/

public section

open scoped MvPowerSeries.WithPiTopology

/-! ### 1. Prefix–Suffix Cut Bridges on `TauCeti.WordSeries` -/

namespace TauCeti.WordSeries

/-- Word-concatenation product coefficient at `w : FreeMonoid ι` indexed by prefix–suffix cut
positions `i : Fin (w.toList.length + 1)`. -/
theorem coeff_mul_eq_sum_fin {ι R : Type*} [Semiring R] (w : FreeMonoid ι)
    (f g : WordSeries ι R) :
    coeff w (f * g) =
      ∑ i : Fin (w.toList.length + 1),
        coeff (FreeMonoid.ofList (w.toList.take i.val)) f *
          coeff (FreeMonoid.ofList (w.toList.drop i.val)) g := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal, ← Fin.sum_univ_eq_sum_range]

/-- Prefix–suffix cut expansion of `coeff (FreeMonoid.ofList w) (f * g)` for `w : List ι`. -/
@[grind =] theorem coeff_mul_ofList {ι R : Type*} [Semiring R] (w : List ι)
    (f g : WordSeries ι R) :
    coeff (FreeMonoid.ofList w) (f * g) =
      ∑ i : Fin (w.length + 1),
        coeff (FreeMonoid.ofList (w.take i.val)) f *
          coeff (FreeMonoid.ofList (w.drop i.val)) g := by
  simpa [FreeMonoid.toList_ofList] using coeff_mul_eq_sum_fin (FreeMonoid.ofList w) f g

/-- Over any nontrivial semiring `R`, distinct single-letter generators `X a` and `X b` do not
commute in `TauCeti.WordSeries ι R`. -/
theorem X_mul_X_ne {ι : Type*} {a b : ι} (hab : a ≠ b) (R : Type*) [Semiring R] [Nontrivial R] :
    (X a : WordSeries ι R) * X b ≠ X b * X a := by
  classical
  intro h
  have hc := congrArg (coeff (FreeMonoid.ofList [a, b])) h
  have h1 : (X a : WordSeries ι R) * X b = monomial (FreeMonoid.ofList [a, b]) 1 := by
    simpa using list_prod_X (R := R) [a, b]
  have h2 : (X b : WordSeries ι R) * X a = monomial (FreeMonoid.ofList [b, a]) 1 := by
    simpa using list_prod_X (R := R) [b, a]
  have hne : FreeMonoid.ofList [a, b] ≠ FreeMonoid.ofList [b, a] := fun heq ↦ by
    have hl := congrArg FreeMonoid.toList heq
    simp only [List.cons.injEq] at hl
    exact hab hl.1
  rw [h1, h2, coeff_monomial, coeff_monomial] at hc
  simp only [↓reduceIte, hne] at hc
  exact one_ne_zero hc

end TauCeti.WordSeries

/-! ### 2. Scoped Product Topology on `TauCeti.WordSeries` -/

namespace WordQuasisymmetric

namespace PiTopology

section Topology
variable {σ R : Type*} [TopologicalSpace R]

private lemma wordSeries_coeff_sum {ι α S : Type*} [AddCommMonoid S] (w : FreeMonoid ι)
    (s : Finset α) (f : α → TauCeti.WordSeries ι S) :
    TauCeti.WordSeries.coeff w (∑ i ∈ s, f i) =
      ∑ i ∈ s, TauCeti.WordSeries.coeff w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Product topology on `TauCeti.WordSeries σ R`, induced from `FreeMonoid σ → R` via
`TauCeti.WordSeries.coeff`. -/
scoped instance instTopologicalSpaceWordSeries :
    TopologicalSpace (TauCeti.WordSeries σ R) :=
  TopologicalSpace.induced (fun f w ↦ TauCeti.WordSeries.coeff w f) Pi.topologicalSpace

open scoped WordQuasisymmetric.PiTopology

/-- Coefficient evaluation `fun f w ↦ TauCeti.WordSeries.coeff w f` is topologically inducing
for the product topology on `TauCeti.WordSeries σ R`. -/
theorem isInducing_coeff :
    Topology.IsInducing
      (fun (f : TauCeti.WordSeries σ R) (w : FreeMonoid σ) ↦ TauCeti.WordSeries.coeff w f) :=
  ⟨by rfl⟩

/-- Coefficient evaluation `fun f w ↦ TauCeti.WordSeries.coeff w f` is a topological embedding
into `FreeMonoid σ → R`. -/
theorem isEmbedding_coeff :
    Topology.IsEmbedding
      (fun (f : TauCeti.WordSeries σ R) (w : FreeMonoid σ) ↦ TauCeti.WordSeries.coeff w f) :=
  ⟨isInducing_coeff, fun _ _ h ↦ TauCeti.WordSeries.ext (congrFun h)⟩

/-- `TauCeti.WordSeries σ R` is Hausdorff whenever `R` is Hausdorff. -/
scoped instance instT2SpaceWordSeries [T2Space R] : T2Space (TauCeti.WordSeries σ R) :=
  isEmbedding_coeff.t2Space

/-- Word-coefficient extraction is continuous in the product topology on
`TauCeti.WordSeries σ R`. -/
theorem continuous_coeff (w : FreeMonoid σ) :
    Continuous (TauCeti.WordSeries.coeff w : TauCeti.WordSeries σ R → R) :=
  (continuous_apply w).comp isInducing_coeff.continuous

/-- Continuity into `TauCeti.WordSeries σ R` holds iff each word-coefficient map is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → TauCeti.WordSeries σ R} :
    Continuous g ↔
      ∀ w : FreeMonoid σ, Continuous (fun x ↦ TauCeti.WordSeries.coeff w (g x)) := by
  rw [continuous_induced_rng, continuous_pi_iff]; rfl

/-- Filter convergence in `TauCeti.WordSeries σ R` holds iff each word coefficient converges. -/
theorem tendsto_iff_coeff_tendsto {ι : Type*} (f : ι → TauCeti.WordSeries σ R)
    (l : Filter ι) (g : TauCeti.WordSeries σ R) :
    Filter.Tendsto f l (nhds g) ↔
      ∀ w : FreeMonoid σ,
        Filter.Tendsto (fun i ↦ TauCeti.WordSeries.coeff w (f i)) l
          (nhds (TauCeti.WordSeries.coeff w g)) := by
  rw [isInducing_coeff.tendsto_nhds_iff, tendsto_pi_nhds]; rfl

/-- `TauCeti.WordSeries σ R` is a topological semiring whenever `R` is a topological semiring. -/
scoped instance instIsTopologicalSemiringWordSeries [Semiring R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring (TauCeti.WordSeries σ R) where
  continuous_add := continuous_iff.mpr fun w ↦ by
    simp only [TauCeti.WordSeries.coeff_add]
    exact continuous_add.comp (((continuous_coeff w).comp continuous_fst).prodMk
      ((continuous_coeff w).comp continuous_snd))
  continuous_mul := continuous_iff.mpr fun w ↦ by
    simp only [TauCeti.WordSeries.coeff_mul_eq_sum_fin]
    exact continuous_finsetSum _ fun i _ ↦ continuous_mul.comp
      (((continuous_coeff (FreeMonoid.ofList (w.toList.take i.val))).comp continuous_fst).prodMk
        ((continuous_coeff (FreeMonoid.ofList (w.toList.drop i.val))).comp continuous_snd))

/-- `TauCeti.WordSeries σ R` is a topological ring whenever `R` is a topological ring. -/
scoped instance instIsTopologicalRingWordSeries [Ring R] [IsTopologicalRing R] :
    IsTopologicalRing (TauCeti.WordSeries σ R) where
  continuous_neg := continuous_iff.mpr fun w ↦ by
    rw [show (fun f : TauCeti.WordSeries σ R ↦ TauCeti.WordSeries.coeff w (-f)) =
        fun f ↦ -TauCeti.WordSeries.coeff w f from
      funext (TauCeti.WordSeries.coeff_neg w)]
    exact continuous_neg.comp (continuous_coeff w)

/-- Unconditional summability in `TauCeti.WordSeries σ R` is characterized wordwise. -/
theorem hasSum_iff_hasSum_coeff [AddCommMonoid R] {ι : Type*} {f : ι → TauCeti.WordSeries σ R}
    {g : TauCeti.WordSeries σ R} :
    HasSum f g ↔
      ∀ w : FreeMonoid σ,
        HasSum (fun i ↦ TauCeti.WordSeries.coeff w (f i)) (TauCeti.WordSeries.coeff w g) := by
  rw [HasSum, tendsto_iff_coeff_tendsto]
  simp only [wordSeries_coeff_sum, HasSum]

/-- Every series in `TauCeti.WordSeries σ R` is the topological sum of its word monomials. -/
theorem hasSum_monomials_self [Semiring R] (f : TauCeti.WordSeries σ R) :
    HasSum
      (fun w : FreeMonoid σ ↦ TauCeti.WordSeries.monomial w (TauCeti.WordSeries.coeff w f)) f := by
  classical
  rw [hasSum_iff_hasSum_coeff]; intro w
  have hfun : (fun u : FreeMonoid σ ↦
      TauCeti.WordSeries.coeff w (TauCeti.WordSeries.monomial u (TauCeti.WordSeries.coeff u f))) =
      fun u : FreeMonoid σ ↦ if u = w then TauCeti.WordSeries.coeff w f else 0 := by
    ext u; rw [TauCeti.WordSeries.coeff_monomial]; by_cases huw : u = w
    · subst huw; simp
    · simp [huw, Ne.symm huw]
  rw [hfun]; exact hasSum_ite_eq w (TauCeti.WordSeries.coeff w f)

end Topology

end PiTopology

/-! ### 3. Bounded-Degree Subalgebra, `NSym` Embedding, and Abelianization -/

open scoped WordQuasisymmetric.PiTopology

/-- The subalgebra of formal noncommutative power series of bounded word length. -/
noncomputable def bddSubalgebra (σ R : Type*) [CommSemiring R] :
    Subalgebra R (TauCeti.WordSeries σ R) where
  carrier := {f | ∃ N : ℕ, ∀ w : FreeMonoid σ, N < w.toList.length →
    TauCeti.WordSeries.coeff w f = 0}
  mul_mem' := by
    rintro _ _ ⟨Nf, hNf⟩ ⟨Ng, hNg⟩
    refine ⟨Nf + Ng, fun w hw ↦ ?_⟩
    rw [TauCeti.WordSeries.coeff_mul_eq_sum_fin]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : Nf < i.val
    · rw [hNf _ (by rw [FreeMonoid.toList_ofList, List.length_take]; have := i.isLt; omega),
        zero_mul]
    · rw [hNg _ (by rw [FreeMonoid.toList_ofList, List.length_drop]; omega), mul_zero]
  one_mem' := ⟨0, fun w hw ↦ by
    classical
    rw [TauCeti.WordSeries.coeff_one]
    exact ite_eq_right_iff.mpr fun h ↦ by subst h; simp at hw⟩
  add_mem' := by
    rintro _ _ ⟨Nf, hNf⟩ ⟨Ng, hNg⟩
    exact ⟨max Nf Ng, fun w hw ↦ by
      rw [TauCeti.WordSeries.coeff_add, hNf w ((le_max_left _ _).trans_lt hw),
        hNg w ((le_max_right _ _).trans_lt hw), add_zero]⟩
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  algebraMap_mem' r := ⟨0, fun w hw ↦ by
    classical
    rw [TauCeti.WordSeries.coeff_algebraMap]
    exact ite_eq_right_iff.mpr fun h ↦ by subst h; simp at hw⟩

@[simp, grind =] theorem mem_bddSubalgebra_iff {σ R : Type*} [CommSemiring R]
    {f : TauCeti.WordSeries σ R} :
    f ∈ bddSubalgebra σ R ↔
      ∃ N : ℕ, ∀ w : FreeMonoid σ, N < w.toList.length → TauCeti.WordSeries.coeff w f = 0 := by
  rfl

/-- Every single-word monomial lies in the bounded-degree subalgebra `bddSubalgebra σ R`. -/
theorem monomial_mem_bddSubalgebra {σ R : Type*} [CommSemiring R] (w : FreeMonoid σ) (r : R) :
    TauCeti.WordSeries.monomial w r ∈ bddSubalgebra σ R :=
  mem_bddSubalgebra_iff.mpr ⟨w.toList.length, fun _ hu ↦ by
    classical
    rw [TauCeti.WordSeries.coeff_monomial]
    exact ite_eq_right_iff.mpr fun h ↦ by subst h; exact absurd hu (lt_irrefl _)⟩

/-- Canonical `R`-algebra embedding of `NSym R` into `TauCeti.WordSeries ℕ+ R` sending
`NSym.HBasis [a]` (`NSym.HGen a`) to `TauCeti.WordSeries.X a`. -/
noncomputable def nsymToPowerSeries (R : Type*) [CommSemiring R] :
    NSym R →ₐ[R] TauCeti.WordSeries ℕ+ R :=
  NSym.lift fun a ↦ TauCeti.WordSeries.X a

@[simp, grind =] theorem nsymToPowerSeries_HBasis (R : Type*) [CommSemiring R] (w : List ℕ+) :
    nsymToPowerSeries R (NSym.HBasis w) =
      TauCeti.WordSeries.monomial (FreeMonoid.ofList w) 1 := by
  rw [nsymToPowerSeries, NSym.lift_HBasis, TauCeti.WordSeries.list_prod_X]

@[simp, grind =] theorem coeff_nsymToPowerSeries (R : Type*) [CommSemiring R] (w : List ℕ+)
    (f : NSym R) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList w) (nsymToPowerSeries R f) = NSym.coeffH w f := by
  classical
  have hinj : Function.Injective (FreeMonoid.ofList : List ℕ+ → FreeMonoid ℕ+) :=
    fun u v h ↦ by simpa using congrArg FreeMonoid.toList h
  conv_lhs => rw [NSym.eq_sum_coeffH_smul_HBasis f]
  rw [map_sum, PiTopology.wordSeries_coeff_sum]
  simp only [AlgHom.map_smul_of_tower, nsymToPowerSeries_HBasis, TauCeti.WordSeries.coeff_smul,
    TauCeti.WordSeries.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hw : w ∈ ((NSym.basisH R).repr f).support
  · rw [Finset.sum_eq_single w
      (fun u _ huw ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hinj h).symm huw)
      (fun hnot ↦ absurd hw hnot)]
    simp
  · rw [Finset.sum_eq_zero fun u hu ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (by cases hinj h; exact hw hu)]
    simp only [Finsupp.mem_support_iff, NSym.basisH_repr_apply, not_not] at hw; exact hw.symm

/-- `nsymToPowerSeries R` is injective for every commutative semiring `R`. -/
theorem nsymToPowerSeries_injective (R : Type*) [CommSemiring R] :
    Function.Injective (nsymToPowerSeries R) := fun _ _ hfg ↦
  NSym.ext_coeffH fun w ↦ by rw [← coeff_nsymToPowerSeries, ← coeff_nsymToPowerSeries, hfg]

/-- Every image of `nsymToPowerSeries R` lies in `bddSubalgebra ℕ+ R`. -/
theorem nsymToPowerSeries_mem_bddSubalgebra (R : Type*) [CommSemiring R] (f : NSym R) :
    nsymToPowerSeries R f ∈ bddSubalgebra ℕ+ R := by
  rw [NSym.eq_sum_coeffH_smul_HBasis f, map_sum]
  refine sum_mem fun w _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, nsymToPowerSeries_HBasis]
  exact Subalgebra.smul_mem (bddSubalgebra ℕ+ R) (monomial_mem_bddSubalgebra _ 1) _

private def wordsInFinset {α : Type*} [DecidableEq α] (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => S.biUnion fun a ↦ (wordsInFinset S n).image (a :: ·)

private lemma mem_wordsInFinset {α : Type*} [DecidableEq α] {S : Finset α} {n : ℕ} {w : List α} :
    w ∈ wordsInFinset S n ↔ w.length = n ∧ ∀ a ∈ w, a ∈ S := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordsInFinset]
  | succ n ih =>
    cases w with
    | nil => simp [wordsInFinset]
    | cons a u =>
      simp only [wordsInFinset, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨_, hb, _, hv, rfl, rfl⟩ ↦ ⟨(ih.mp hv).1, hb, (ih.mp hv).2⟩,
        fun ⟨hlen, ha, hu⟩ ↦ ⟨a, ha, u, ih.mpr ⟨hlen, hu⟩, rfl, rfl⟩⟩

/-- Finite set of all words `w : List ℕ+` with prescribed abelian (Parikh) vector `m`. -/
def wordsWithAbelianVector (m : ℕ+ →₀ ℕ) : Finset (List ℕ+) :=
  (wordsInFinset m.support (m.sum fun _ c ↦ c)).filter fun w ↦ w.abelianVector = m

@[simp, grind =] theorem mem_wordsWithAbelianVector {m : ℕ+ →₀ ℕ} {w : List ℕ+} :
    w ∈ wordsWithAbelianVector m ↔ w.abelianVector = m := by
  simp only [wordsWithAbelianVector, Finset.mem_filter, mem_wordsInFinset, and_iff_right_iff_imp]
  rintro rfl
  exact ⟨w.sum_abelianVector_eq_length.symm, fun a ha ↦ by
    rw [List.support_abelianVector]; exact List.mem_toFinset.mpr ha⟩

private noncomputable def abelianizeFun (R : Type*) [CommSemiring R]
    (f : TauCeti.WordSeries ℕ+ R) : MvPowerSeries ℕ+ R :=
  fun m ↦ ∑ w ∈ wordsWithAbelianVector m, TauCeti.WordSeries.coeff (FreeMonoid.ofList w) f

@[simp] private lemma coeff_abelianizeFun (R : Type*) [CommSemiring R] (m : ℕ+ →₀ ℕ)
    (f : TauCeti.WordSeries ℕ+ R) :
    MvPowerSeries.coeff (R := R) m (abelianizeFun R f) =
      ∑ w ∈ wordsWithAbelianVector m, TauCeti.WordSeries.coeff (FreeMonoid.ofList w) f := rfl

private lemma abelianizeFun_monomial (R : Type*) [CommSemiring R] (w : FreeMonoid ℕ+) (r : R) :
    abelianizeFun R (TauCeti.WordSeries.monomial w r) =
      MvPowerSeries.monomial w.toList.abelianVector r := by
  classical
  ext m; rw [coeff_abelianizeFun, MvPowerSeries.coeff_monomial]
  by_cases hm : m = w.toList.abelianVector
  · subst hm; simp only [↓reduceIte]
    rw [Finset.sum_eq_single w.toList
      (fun u _ huw ↦ by
        rw [TauCeti.WordSeries.coeff_monomial]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by
          simpa using congrArg FreeMonoid.toList h) huw)
      (fun hw ↦ absurd (mem_wordsWithAbelianVector.mpr rfl) hw)]
    simp [TauCeti.WordSeries.coeff_monomial]
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [mem_wordsWithAbelianVector] at hu
    rw [TauCeti.WordSeries.coeff_monomial]
    refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hm
    have h' := congrArg FreeMonoid.toList h
    rw [FreeMonoid.toList_ofList] at h'
    rw [← h', hu]

private lemma wordSeries_one_eq_monomial (R : Type*) [Semiring R] :
    (1 : TauCeti.WordSeries ℕ+ R) = TauCeti.WordSeries.monomial 1 1 := by
  classical ext w; simp [TauCeti.WordSeries.coeff_one, TauCeti.WordSeries.coeff_monomial]

private lemma wordSeries_C_eq_monomial (R : Type*) [CommSemiring R] (r : R) :
    (TauCeti.WordSeries.C r : TauCeti.WordSeries ℕ+ R) = TauCeti.WordSeries.monomial 1 r := by
  classical ext w; simp [TauCeti.WordSeries.coeff_C, TauCeti.WordSeries.coeff_monomial]

/-- Abelianization `R`-algebra homomorphism `TauCeti.WordSeries ℕ+ R →ₐ[R] MvPowerSeries ℕ+ R`
summing coefficients over all words with a given abelian vector. -/
noncomputable def abelianize (R : Type*) [CommSemiring R] :
    TauCeti.WordSeries ℕ+ R →ₐ[R] MvPowerSeries ℕ+ R where
  toFun := abelianizeFun R
  map_one' := by
    rw [wordSeries_one_eq_monomial, abelianizeFun_monomial]
    simp [FreeMonoid.toList_one, MvPowerSeries.monomial_zero_one]
  map_mul' f g := by
    ext m; rw [coeff_abelianizeFun, MvPowerSeries.coeff_mul]
    simp only [coeff_abelianizeFun, TauCeti.WordSeries.coeff_mul_ofList, Finset.sum_mul_sum,
      ← Finset.sum_product']
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ ↦ ⟨((p.1.take p.2.val).abelianVector, (p.1.drop p.2.val).abelianVector),
        (p.1.take p.2.val, p.1.drop p.2.val)⟩)
      (fun ⟨w, i⟩ hp ↦ by
        simp only [Finset.mem_sigma, mem_wordsWithAbelianVector, Finset.mem_univ, and_true] at hp
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          mem_wordsWithAbelianVector, and_true, ← List.abelianVector_append,
          List.take_append_drop, hp])
      (fun ⟨w₁, i₁⟩ _ ⟨w₂, i₂⟩ _ heq ↦ by
        simp only [Sigma.ext_iff, Prod.ext_iff, heq_eq_eq] at heq
        rcases heq with ⟨_, htake, hdrop⟩
        have hw : w₁ = w₂ := by
          rw [← List.take_append_drop i₁.val w₁, htake, hdrop, List.take_append_drop]
        subst hw
        have hlen := congrArg List.length htake
        simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ i₁.isLt),
          Nat.min_eq_left (Nat.le_of_lt_succ i₂.isLt)] at hlen
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hlen)))
      (fun ⟨pq, uv⟩ hpquv ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          mem_wordsWithAbelianVector] at hpquv
        rcases hpquv with ⟨hpq, hu, hv⟩
        exact ⟨⟨uv.1 ++ uv.2, ⟨uv.1.length, by simp⟩⟩, by
          simp [List.abelianVector_append, hu, hv, hpq], by simp [hu, hv]⟩)
      (fun _ _ ↦ rfl)
  map_zero' := by ext m; simp
  map_add' f g := by ext m; simp [Finset.sum_add_distrib]
  commutes' r := by
    ext m
    rw [TauCeti.WordSeries.algebraMap_eq_C, wordSeries_C_eq_monomial, abelianizeFun_monomial]
    simp [FreeMonoid.toList_one, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]

@[simp, grind =] theorem coeff_abelianize (R : Type*) [CommSemiring R] (m : ℕ+ →₀ ℕ)
    (f : TauCeti.WordSeries ℕ+ R) :
    MvPowerSeries.coeff (R := R) m (abelianize R f) =
      ∑ w ∈ wordsWithAbelianVector m, TauCeti.WordSeries.coeff (FreeMonoid.ofList w) f := by rfl

@[simp, grind =] theorem abelianize_monomial (R : Type*) [CommSemiring R] (w : FreeMonoid ℕ+)
    (r : R) :
    abelianize R (TauCeti.WordSeries.monomial w r) =
      MvPowerSeries.monomial w.toList.abelianVector r :=
  abelianizeFun_monomial R w r

/-- `abelianize R` is continuous with respect to the product topologies on both sides. -/
theorem continuous_abelianize (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [ContinuousAdd R] : Continuous (abelianize R) :=
  continuous_pi fun m ↦ by
    rw [show (fun f : TauCeti.WordSeries ℕ+ R ↦ (abelianize R f) m) =
        fun f ↦ ∑ w ∈ wordsWithAbelianVector m, TauCeti.WordSeries.coeff (FreeMonoid.ofList w) f
      from funext (coeff_abelianize R m)]
    exact continuous_finsetSum _ fun w _ ↦ PiTopology.continuous_coeff (FreeMonoid.ofList w)

/-- `abelianize R` is surjective via lexicographic normal forms. -/
theorem abelianize_surjective (R : Type*) [CommSemiring R] :
    Function.Surjective (abelianize R) := fun F ↦ by
  refine ⟨TauCeti.WordSeries.mk fun w ↦
    if w.toList.lexNormalForm = w.toList then
      MvPowerSeries.coeff w.toList.abelianVector F
    else 0, ?_⟩
  ext m; rw [coeff_abelianize]
  let w₁ := (Finsupp.toMultiset m).toList
  have hw₀_ab : w₁.lexNormalForm.abelianVector = m := by
    rw [List.abelianVector_eq_of_perm w₁.perm_lexNormalForm, List.abelianVector_def,
      Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
  have hw₀_lex : w₁.lexNormalForm.lexNormalForm = w₁.lexNormalForm := List.lexNormalForm_idem w₁
  rw [Finset.sum_eq_single w₁.lexNormalForm]
  · simp [hw₀_lex, hw₀_ab]
  · intro u hu huw₀
    rw [mem_wordsWithAbelianVector] at hu
    simp only [TauCeti.WordSeries.coeff_mk]
    split_ifs with hulex
    · have hperm : u.Perm w₁.lexNormalForm :=
        List.abelianVector_eq_iff_perm.mp (hu.trans hw₀_ab.symm)
      exact absurd (hulex.symm.trans ((List.lexNormalForm_eq_iff_perm.mpr hperm).trans hw₀_lex))
        huw₀
    · rfl
  · intro hw₀_notMem; exact absurd (mem_wordsWithAbelianVector.mpr hw₀_ab) hw₀_notMem

/-- `abelianize R` preserves bounded total degree. -/
theorem coeff_abelianize_eq_zero_of_length_bound {R : Type*} [CommSemiring R]
    {f : TauCeti.WordSeries ℕ+ R} {N : ℕ}
    (hf : ∀ w : FreeMonoid ℕ+, N < w.toList.length → TauCeti.WordSeries.coeff w f = 0)
    {m : ℕ+ →₀ ℕ} (hm : N < (m.sum fun _ c ↦ c)) :
    MvPowerSeries.coeff (R := R) m (abelianize R f) = 0 := by
  rw [coeff_abelianize]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [mem_wordsWithAbelianVector] at hw
  exact hf (FreeMonoid.ofList w) (by
    rw [FreeMonoid.toList_ofList, ← w.sum_abelianVector_eq_length, hw]; exact hm)

/-- Under `abelianize R`, `X a * X b` and `X b * X a` map to the same multivariate formal power
series. -/
theorem abelianize_X_mul_eq (R : Type*) [CommSemiring R] (a b : ℕ+) :
    abelianize R (TauCeti.WordSeries.X a * TauCeti.WordSeries.X b) =
      abelianize R (TauCeti.WordSeries.X b * TauCeti.WordSeries.X a) := by
  rw [map_mul, mul_comm, ← map_mul]

/-- Over any nontrivial commutative semiring `R`, `abelianize R` is not injective. -/
theorem abelianize_not_injective (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ Function.Injective (abelianize R) := fun hinj ↦
  TauCeti.WordSeries.X_mul_X_ne (show (1 : ℕ+) ≠ 2 by decide) R
    (hinj (abelianize_X_mul_eq R 1 2))

end WordQuasisymmetric
