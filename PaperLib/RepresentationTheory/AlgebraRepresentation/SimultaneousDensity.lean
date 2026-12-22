module

public import PaperLib.RepresentationTheory.AlgebraRepresentation.Contragredient
public import PaperLib.RepresentationTheory.AlgebraRepresentation.OuterTwist
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RingTheory.CompositionSeries.Additivity

import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Simultaneous Burnside–Wedderburn Density, Constituent Extraction, and Modular Obstructions

Let $k$ be a commutative semiring or field and let $A$ be an associative unital $k$-algebra. Over
an arbitrary field $k$ (of arbitrary characteristic, not necessarily algebraically closed), this
module establishes simultaneous Burnside–Wedderburn density for finite pairwise non-isomorphic
families of finite-dimensional Schur-split simple left $A$-modules, extracts finite pairwise
non-isomorphic simple constituent representatives along composition series without Artinian ring
assumptions on $A$, and constructs the sharp structural counterexample modules illustrating the
semisimplicity and characteristic-$p$ hypotheses in the Brauer–Nesbitt theorem:

1. **Product action homomorphism and simultaneous Burnside–Wedderburn density**:
   defines the bundled coordinatewise action homomorphism `Algebra.piLsmul`
   ($A \to_k \prod_{i \in \iota} \mathrm{End}_k(S_i)$) over any commutative semiring $k$ and
   arbitrary index type $\iota$; proves over any field $k$ and finite $\iota$ that every
   $A$-endomorphism of $\prod_{i \in \iota} S_i$ acts diagonally by $k$-scalars
   (`Module.IsSchurSplit.end_pi_exists_smul`), deduces surjectivity of `Algebra.piLsmul`
   (`Module.IsSchurSplit.piLsmul_surjective`) and single-factor operator isolation
   (`Module.IsSchurSplit.exists_lsmul_eq_and_eq_zero_of_ne`), constructs a characteristic-free
   idempotent $k$-endomorphism of trace $1$ on any nontrivial finite-dimensional $k$-vector space
   (`Module.exists_isIdempotentElem_end_trace_eq_one`), and exhibits both positive and negative
   surjectivity witnesses over $\mathbb{Q}$.
2. **Finite-length simple constituent representatives without `IsArtinianRing A`**:
   records $k$-finite-dimensionality (`CompositionSeries.finiteDimensional_subquotient`) of
   composition subquotients; extracts from any composition series $s$ a finite subset of indices
   $I \subseteq \mathrm{Fin}\,s.\mathrm{length}$ whose subquotients are pairwise non-isomorphic over
   $A$ and represent every factor of $s$ (`CompositionSeries.exists_pairwise_noniso_finset`); and
   characterizes non-vanishing Jordan–Hölder multiplicity via membership in $I$
   (`CompositionSeries.jordanHolderMultiplicity_ne_zero_iff_exists_mem`).
3. **Sharp structural counterexamples for Brauer–Nesbitt hypotheses**:
   equips `Submodule.compatibleEndSubalgebra` with its canonical ring and finite-length module
   instances over commutative rings and fields; proves on the upper-triangular subalgebra
   $T_2(k) \subseteq \mathrm{End}_k(k^2)$ over any field $k$ that the invariant line $L$ and
   quotient $k^2 / L$ are $1$-dimensional simple $T_2(k)$-modules whose direct product
   $L \times (k^2 / L)$ is semisimple and shares all Jordan–Hölder multiplicities with $k^2$
   (`Submodule.jordanHolderMultiplicity_upperTriangular_eq_semisimplification`) yet is not
   $T_2(k)$-isomorphic to $k^2$
   (`Submodule.isEmpty_upperTriangular_linearEquiv_semisimplification`);
   and computes $[k^n : k] = n$ versus $[\{0\} : k] = 0$ over any field $k$
   (`Module.jordanHolderMultiplicity_self`, `Module.jordanHolderMultiplicity_fin_fun_self`,
   `Module.jordanHolderMultiplicity_punit_self`).

## Main declarations

* `Algebra.piLsmul`, `Algebra.piLsmul_def`, `Algebra.piLsmul_apply`,
  `Algebra.piLsmul_apply_apply`: bundled product action $k$-algebra homomorphism
  $A \to_k \prod_i \mathrm{End}_k(S_i)$.
* `Module.IsSchurSplit.end_pi_exists_smul`, `Module.IsSchurSplit.piLsmul_surjective`,
  `Module.IsSchurSplit.exists_lsmul_eq_and_eq_zero_of_ne`,
  `Module.exists_isIdempotentElem_end_trace_eq_one`,
  `Module.exists_piLsmul_surjective_and_not_piLsmul_surjective_rat`: simultaneous
  Burnside–Wedderburn density, single-factor isolation, rank-one trace-one projections, and
  separation witnesses over $\mathbb{Q}$.
* `CompositionSeries.finiteDimensional_subquotient`,
  `CompositionSeries.exists_pairwise_noniso_finset`,
  `CompositionSeries.jordanHolderMultiplicity_ne_zero_iff_exists_mem`: simple constituent extraction
  without Artinian ring assumptions.
* `Submodule.instRingCompatibleEndSubalgebra`,
  `Submodule.instIsNoetherianCompatibleEndSubalgebra`,
  `Submodule.instIsArtinianCompatibleEndSubalgebra`,
  `Submodule.finrank_upperTriangularLine`,
  `Submodule.finrank_quotient_upperTriangularLine`,
  `Submodule.isSimpleModule_upperTriangularLine`,
  `Submodule.isSimpleModule_quotient_upperTriangularLine`,
  `Submodule.isSemisimpleModule_upperTriangular_semisimplification`,
  `Submodule.isEmpty_upperTriangular_linearEquiv_semisimplification`,
  `Submodule.jordanHolderMultiplicity_upperTriangular_eq_semisimplification`,
  `Module.jordanHolderMultiplicity_self`,
  `Module.jordanHolderMultiplicity_fin_fun_self`,
  `Module.jordanHolderMultiplicity_punit_self`: upper-triangular semisimplification and field
  multiplicity obstructions.
-/

@[expose] public section

universe u v w z

/-! ### 1. Bundled product action homomorphism and simultaneous Burnside–Wedderburn density -/

namespace Algebra

section PiLsmul

variable (k : Type u) (A : Type v) {ι : Type z} (S : ι → Type w)
  [CommSemiring k] [Semiring A] [Algebra k A]
  [∀ i, AddCommMonoid (S i)] [∀ i, Module k (S i)] [∀ i, Module A (S i)]
  [∀ i, IsScalarTower k A (S i)]

/-- The **product action homomorphism** $\rho_{\prod} : A \to_k \prod_{i \in \iota}
\mathrm{End}_k(S_i)$ sending $a \in A$ to the family of $k$-linear action operators
$(\rho_{S_i}(a))_{i \in \iota}$. -/
def piLsmul : A →ₐ[k] ∀ i : ι, Module.End k (S i) :=
  AlgHom.pi fun i ↦ Algebra.lsmul k k (S i)

/-- Definitional formula for `Algebra.piLsmul` via `AlgHom.pi` and `Algebra.lsmul`. -/
theorem piLsmul_def :
    piLsmul k A S = AlgHom.pi fun i ↦ Algebra.lsmul k k (S i) := rfl

variable {k A S}

/-- The $i$-th coordinate of `Algebra.piLsmul k A S a` is the left-multiplication operator
`Algebra.lsmul k k (S i) a`. -/
@[simp, grind =]
theorem piLsmul_apply (a : A) (i : ι) :
    piLsmul k A S a i = Algebra.lsmul k k (S i) a := rfl

/-- Evaluating `Algebra.piLsmul k A S a i` at a vector $v \in S_i$ computes $a \cdot v$. -/
theorem piLsmul_apply_apply (a : A) (i : ι) (v : S i) :
    piLsmul k A S a i v = a • v := rfl

end PiLsmul

end Algebra

namespace Module

section SimultaneousDensity

variable {k : Type u} {A : Type v} {ι : Type z} {S : ι → Type w}
  [Field k] [Ring A] [Algebra k A]
  [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module A (S i)]
  [∀ i, IsScalarTower k A (S i)]

/-- **Diagonal scalar endomorphisms on a finite product of pairwise non-isomorphic Schur-split
modules.** If $\{S_i\}_{i \in \iota}$ is a finite family of Schur-split simple left $A$-modules
over an arbitrary field $k$ with $S_i \not\simeq_A S_j$ for $i \ne j$, then every $A$-linear
endomorphism $F \in \mathrm{End}_A(\prod_i S_i)$ acts on each coordinate $i$ by a scalar
$c_i \in k$. -/
theorem IsSchurSplit.end_pi_exists_smul [Finite ι]
    (hsplit : ∀ i : ι, IsSchurSplit k A (S i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j))
    (F : Module.End A (∀ i : ι, S i)) (i : ι) :
    ∃ c : k, ∀ x : (∀ j : ι, S j), F x i = c • x i := by
  classical
  let := Fintype.ofFinite ι
  have hsimple : ∀ j : ι, IsSimpleModule A (S j) := fun j ↦ (hsplit j).isSimpleModule
  obtain ⟨c, hc⟩ := (hsplit i).exists_smul_eq (LinearMap.proj i ∘ₗ F ∘ₗ LinearMap.single A S i)
  refine ⟨c, fun x ↦ ?_⟩
  have hsum : x = ∑ j : ι, LinearMap.single A S j (x j) := by
    ext r
    simp
  conv_lhs => rw [hsum]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · exact hc (x i)
  · intro j _ hji
    have hzero : LinearMap.proj i ∘ₗ F ∘ₗ LinearMap.single A S j = 0 :=
      TauCeti.hom_eq_zero_of_isEmpty_linearEquiv (hnoniso hji) _
    simpa using LinearMap.congr_fun hzero (x j)
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- **Simultaneous Burnside–Wedderburn surjectivity.** Over an arbitrary field $k$, for any finite
family $\{S_i\}_{i \in \iota}$ of finite-dimensional Schur-split simple left $A$-modules that are
pairwise non-isomorphic over $A$, the product action homomorphism
$\rho_{\prod} : A \to \prod_{i \in \iota} \mathrm{End}_k(S_i)$ is surjective. -/
theorem IsSchurSplit.piLsmul_surjective [Finite ι] [∀ i, FiniteDimensional k (S i)]
    (hsplit : ∀ i : ι, IsSchurSplit k A (S i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j)) :
    Function.Surjective (Algebra.piLsmul k A S) := by
  let := Fintype.ofFinite ι
  have hsimple : ∀ i : ι, IsSimpleModule A (S i) := fun i ↦ (hsplit i).isSimpleModule
  have : Module.Finite (Module.End A (∀ i : ι, S i)) (∀ i : ι, S i) :=
    Module.Finite.of_restrictScalars_finite k (Module.End A (∀ i : ι, S i)) (∀ i : ι, S i)
  intro T
  let T' : Module.End (Module.End A (∀ i : ι, S i)) (∀ i : ι, S i) :=
    { toFun := fun x i ↦ T i (x i)
      map_add' := fun x y ↦ funext fun i ↦ (T i).map_add (x i) (y i)
      map_smul' := fun F x ↦ funext fun i ↦ by
        obtain ⟨c, hc⟩ := IsSchurSplit.end_pi_exists_smul hsplit hnoniso F i
        simp only [Module.End.smul_def, RingHom.id_apply, hc]
        exact (T i).map_smul c (x i) }
  obtain ⟨a, ha⟩ :=
    Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := ∀ i : ι, S i) T'
  refine ⟨a, funext fun i ↦ LinearMap.ext fun v ↦ ?_⟩
  classical
  have hx := congrFun (LinearMap.congr_fun ha (Pi.single i v)) i
  simpa [T'] using hx

/-- **Single-factor operator isolation.** Given a finite pairwise non-isomorphic family
$\{S_i\}_{i \in \iota}$ of finite-dimensional Schur-split simple left $A$-modules over an arbitrary
field $k$, an index $i_0 \in \iota$, and any $k$-linear endomorphism
$T \in \mathrm{End}_k(S_{i_0})$,
there exists $a \in A$ acting as $T$ on $S_{i_0}$ and as $0$ on $S_j$ for every $j \ne i_0$. -/
theorem IsSchurSplit.exists_lsmul_eq_and_eq_zero_of_ne [Finite ι] [∀ i, FiniteDimensional k (S i)]
    (hsplit : ∀ i : ι, IsSchurSplit k A (S i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j))
    (i₀ : ι) (T : Module.End k (S i₀)) :
    ∃ a : A, Algebra.lsmul k k (S i₀) a = T ∧
      ∀ j : ι, j ≠ i₀ → Algebra.lsmul k k (S j) a = 0 := by
  classical
  obtain ⟨a, ha⟩ := IsSchurSplit.piLsmul_surjective hsplit hnoniso (Pi.single i₀ T)
  refine ⟨a, ?_, fun j hj ↦ ?_⟩
  · simpa using congrFun ha i₀
  · simpa [Pi.single_eq_of_ne hj] using congrFun ha j

end SimultaneousDensity

section TraceOneIdempotent

variable {k : Type u} {V : Type w}
  [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]

/-- **Characteristic-free rank-one trace-one projection.** Every nontrivial finite-dimensional
vector space $V$ over an arbitrary field $k$ (regardless of characteristic, even when
$\mathrm{char}(k) \mid \dim_k V$) admits an idempotent $k$-linear endomorphism
$P \in \mathrm{End}_k(V)$ satisfying $\mathrm{tr}_k(P) = 1_k$. -/
theorem exists_isIdempotentElem_end_trace_eq_one :
    ∃ P : Module.End k V, IsIdempotentElem P ∧ LinearMap.trace k V P = 1 := by
  let b := Module.Free.chooseBasis k V
  obtain ⟨i₀⟩ : Nonempty (Module.Free.ChooseBasisIndex k V) := b.index_nonempty
  let P : Module.End k V := (b.coord i₀).smulRight (b i₀)
  refine ⟨P, ?_, by simp [P]⟩
  ext v
  simp [P]

end TraceOneIdempotent

section SimultaneousDensityWitnesses

/-- Active positive and negative witnesses for `Algebra.piLsmul` surjectivity over $\mathbb{Q}$:
on $A = \mathbb{Q} \times \mathbb{Q}$, the two-element family of non-isomorphic projection
Schur-split simple modules yields a surjective product action homomorphism, whereas repeating the
first projection module twice fails surjectivity when pairwise non-isomorphism is dropped. -/
theorem exists_piLsmul_surjective_and_not_piLsmul_surjective_rat :
    let S : Bool → Type := fun b ↦
      Algebra.TwistModule (if b then AlgHom.fst ℚ ℚ ℚ else AlgHom.snd ℚ ℚ ℚ) ℚ
    (∀ b : Bool, IsSchurSplit ℚ (ℚ × ℚ) (S b)) ∧
      (Pairwise fun i j : Bool ↦ IsEmpty (S i ≃ₗ[ℚ × ℚ] S j)) ∧
      Function.Surjective (Algebra.piLsmul ℚ (ℚ × ℚ) S) ∧
      ¬ Function.Surjective
        (Algebra.piLsmul ℚ (ℚ × ℚ)
          (fun _ : Bool ↦ Algebra.TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ)) := by
  let S : Bool → Type := fun b ↦
    Algebra.TwistModule (if b then AlgHom.fst ℚ ℚ ℚ else AlgHom.snd ℚ ℚ ℚ) ℚ
  have hsplit_self : IsSchurSplit ℚ ℚ ℚ :=
    isSchurSplit_iff_lsmul_surjective.mpr fun T ↦
      ⟨T 1, LinearMap.ext fun x ↦ by
        have hx : T x = x • T 1 := by simpa using T.map_smul x 1
        rw [hx, smul_eq_mul, mul_comm]; rfl⟩
  have hsplit : ∀ b : Bool, IsSchurSplit ℚ (ℚ × ℚ) (S b) := by
    rintro (_ | _)
    · change IsSchurSplit ℚ (ℚ × ℚ) (Algebra.TwistModule (AlgHom.snd ℚ ℚ ℚ) ℚ)
      exact (isSchurSplit_iff _ _ _).mpr ⟨inferInstance,
        (Algebra.TwistModule.algebraMap_end_surjective_iff_of_surjective
          Prod.snd_surjective).mpr hsplit_self.algebraMap_end_surjective⟩
    · change IsSchurSplit ℚ (ℚ × ℚ) (Algebra.TwistModule (AlgHom.fst ℚ ℚ ℚ) ℚ)
      exact (isSchurSplit_iff _ _ _).mpr ⟨inferInstance,
        (Algebra.TwistModule.algebraMap_end_surjective_iff_of_surjective
          Prod.fst_surjective).mpr hsplit_self.algebraMap_end_surjective⟩
  have hnoniso : Pairwise fun i j : Bool ↦ IsEmpty (S i ≃ₗ[ℚ × ℚ] S j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact Algebra.TwistModule.isEmpty_snd_linearEquiv_fst ℚ
    · exact ⟨fun e ↦ (Algebra.TwistModule.isEmpty_snd_linearEquiv_fst ℚ).false e.symm⟩
    · exact (hij rfl).elim
  refine ⟨hsplit, hnoniso, IsSchurSplit.piLsmul_surjective hsplit hnoniso, fun hsurj ↦ ?_⟩
  obtain ⟨a, ha⟩ := hsurj fun b ↦ if b then LinearMap.id else 0
  have htrue := LinearMap.congr_fun (congrFun ha true)
    (Algebra.TwistModule.of (AlgHom.fst ℚ ℚ ℚ) ℚ 1)
  have hfalse := LinearMap.congr_fun (congrFun ha false)
    (Algebra.TwistModule.of (AlgHom.fst ℚ ℚ ℚ) ℚ 1)
  simp only [Algebra.piLsmul_apply, Algebra.lsmul_coe, Bool.false_eq_true, ↓reduceIte,
    LinearMap.id_apply, LinearMap.zero_apply] at htrue hfalse
  have h10 : Algebra.TwistModule.of (AlgHom.fst ℚ ℚ ℚ) ℚ 1 = 0 := htrue.symm.trans hfalse
  simpa using congrArg (Algebra.TwistModule.of (AlgHom.fst ℚ ℚ ℚ) ℚ).symm h10

end SimultaneousDensityWitnesses

end Module

/-! ### 2. Finite-length simple constituent representatives without `IsArtinianRing A` -/

namespace CompositionSeries

section ArbitraryRing

variable {A : Type u} {X : Type v} [Ring A] [AddCommGroup X] [Module A X]

/-- **Pairwise non-isomorphic simple constituent representatives of a composition series.** Over any
ring $A$ and left $A$-module $X$, every composition series $s$ of $A$-submodules of $X$ admits a
subset of indices $I \subseteq \mathrm{Fin}\,s.\mathrm{length}$ whose subquotients are pairwise
non-isomorphic over $A$ and represent up to $A$-linear isomorphism every subquotient of $s$. -/
theorem exists_pairwise_noniso_finset
    (s : CompositionSeries (Submodule A X)) :
    ∃ I : Finset (Fin s.length),
      ((I : Set (Fin s.length)).Pairwise fun i j ↦
        IsEmpty ((↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) ≃ₗ[A]
          (↥(s j.succ) ⧸ Submodule.comap (s j.succ).subtype (s j.castSucc)))) ∧
      ∀ r : Fin s.length, ∃ i ∈ I,
        Nonempty ((↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) ≃ₗ[A]
          (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc))) := by
  classical
  let Q (i : Fin s.length) := ↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)
  have haux : ∀ S : Finset (Fin s.length), ∃ I : Finset (Fin s.length),
      I ⊆ S ∧
      ((I : Set (Fin s.length)).Pairwise fun i j ↦ IsEmpty (Q i ≃ₗ[A] Q j)) ∧
      ∀ r ∈ S, ∃ i ∈ I, Nonempty (Q r ≃ₗ[A] Q i) := by
    intro S
    refine Finset.induction_on S ⟨∅, Finset.Subset.refl _, by simp, by simp⟩ ?_
    intro a S _ ⟨I, hIS, hpair, hrep⟩
    by_cases hex : ∃ i ∈ I, Nonempty (Q a ≃ₗ[A] Q i)
    · refine ⟨I, hIS.trans (Finset.subset_insert a S), hpair, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrS
      · exact hex
      · exact hrep r hrS
    · push Not at hex
      refine ⟨insert a I, Finset.insert_subset_insert a hIS, ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine hpair.insert fun i hi _ ↦ ⟨hex i hi, ⟨fun e ↦ (hex i hi).false e.symm⟩⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · exact ⟨r, Finset.mem_insert_self r I, ⟨LinearEquiv.refl A (Q r)⟩⟩
        · obtain ⟨i, hi, he⟩ := hrep r hrS
          exact ⟨i, Finset.mem_insert_of_mem hi, he⟩
  obtain ⟨I, -, hpair, hrep⟩ := haux Finset.univ
  exact ⟨I, hpair, fun r ↦ hrep r (Finset.mem_univ r)⟩

/-- **Constituent support characterization of Jordan–Hölder multiplicity.** For a composition series
$s$ of a finite-length left $A$-module $X$ running from $\bot$ to $\top$ and any index set
$I \subseteq \mathrm{Fin}\,s.\mathrm{length}$ representing every subquotient of $s$, a left
$A$-module $T$ satisfies $[X : T] \ne 0$ if and only if $T$ is $A$-linearly isomorphic to the
subquotient at some $i \in I$. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_mem
    [IsNoetherian A X] [IsArtinian A X]
    {s : CompositionSeries (Submodule A X)} (hs_bot : s.head = ⊥) (hs_top : s.last = ⊤)
    {I : Finset (Fin s.length)}
    (hrep : ∀ r : Fin s.length, ∃ i ∈ I,
      Nonempty ((↥(s r.succ) ⧸ Submodule.comap (s r.succ).subtype (s r.castSucc)) ≃ₗ[A]
        (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc))))
    (T : Type w) [AddCommGroup T] [Module A T] :
    TauCeti.jordanHolderMultiplicity A X T ≠ 0 ↔
      ∃ i ∈ I, Nonempty
        ((↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) ≃ₗ[A] T) := by
  rw [TauCeti.jordanHolderMultiplicity_ne_zero_iff s hs_bot hs_top T]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨i, _, ⟨e⟩⟩ ↦ ⟨i, TauCeti.isCompositionFactorAt_iff.mpr ⟨e⟩⟩⟩
  obtain ⟨e₁⟩ := TauCeti.isCompositionFactorAt_iff.mp hr
  obtain ⟨i, hi, ⟨e₂⟩⟩ := hrep r
  exact ⟨i, hi, ⟨e₂.symm.trans e₁⟩⟩

end ArbitraryRing

section FiniteLengthOfFiniteDimensional

variable (k : Type z) {A : Type u} {X : Type v}
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X] [FiniteDimensional k X]

/-- Every composition subquotient $s(i+1) / s(i)$ of a left $A$-module $X$ that is
finite-dimensional over $k$ is itself finite-dimensional over $k$. -/
theorem finiteDimensional_subquotient
    (s : CompositionSeries (Submodule A X)) (i : Fin s.length) :
    FiniteDimensional k (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) := by
  let U : Submodule k X := (s i.succ).restrictScalars k
  let V : Submodule k ↥(s i.succ) :=
    (Submodule.comap (s i.succ).subtype (s i.castSucc)).restrictScalars k
  have hU : FiniteDimensional k U := inferInstance
  have _ : FiniteDimensional k ↥(s i.succ) := hU
  exact Module.Finite.of_surjective V.mkQ (Submodule.mkQ_surjective V)

end FiniteLengthOfFiniteDimensional

end CompositionSeries

/-! ### 3. Sharp structural counterexamples for Brauer–Nesbitt hypotheses -/

namespace Submodule

section CompatibleEndSubalgebraRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Associative unital ring structure on the stabilizer subalgebra `W.compatibleEndSubalgebra`
when `R` is a commutative ring and `V` is an `R`-module. -/
instance instRingCompatibleEndSubalgebra (W : Submodule R V) :
    Ring (PaperLib.Submodule.compatibleEndSubalgebra W) :=
  Subalgebra.toRing (R := R) (A := Module.End R V) (PaperLib.Submodule.compatibleEndSubalgebra W)

end CompatibleEndSubalgebraRing

section CompatibleEndSubalgebraFiniteLength

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Any finite-dimensional $k$-vector space $V$ is Noetherian over the stabilizer subalgebra
`W.compatibleEndSubalgebra` of any $k$-subspace $W \le V$. -/
instance instIsNoetherianCompatibleEndSubalgebra (W : Submodule k V) :
    IsNoetherian (PaperLib.Submodule.compatibleEndSubalgebra W) V :=
  isNoetherian_of_tower k inferInstance

/-- Any finite-dimensional $k$-vector space $V$ is Artinian over the stabilizer subalgebra
`W.compatibleEndSubalgebra` of any $k$-subspace $W \le V$. -/
instance instIsArtinianCompatibleEndSubalgebra (W : Submodule k V) :
    IsArtinian (PaperLib.Submodule.compatibleEndSubalgebra W) V :=
  isArtinian_of_tower k inferInstance

end CompatibleEndSubalgebraFiniteLength

section UpperTriangularSemisimplification

variable (k : Type*) [Field k]

/-- Over any field $k$, the lifted coordinate line $L = k \cdot (1, 0)$ has $k$-dimension $1$. -/
theorem finrank_upperTriangularLine :
    Module.finrank k
      (Submodule.span k {![(1 : k), 0]} :
        Submodule k (Fin 2 → k)).toCompatibleEndSubmodule = 1 := by
  change Module.finrank k
    ((Submodule.span k {![(1 : k), 0]} :
      Submodule k (Fin 2 → k)).toCompatibleEndSubmodule.restrictScalars k) = 1
  rw [restrictScalars_toCompatibleEndSubmodule]
  exact finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 0)

/-- Over any field $k$, the quotient $k^2 / L$ of $k^2$ by the lifted line $L = k \cdot (1, 0)$ has
$k$-dimension $1$. -/
theorem finrank_quotient_upperTriangularLine :
    Module.finrank k
      ((Fin 2 → k) ⧸
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule) =
      1 := by
  let L := (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule
  let e : ((Fin 2 → k) ⧸ L) ≃ₗ[k] ((Fin 2 → k) ⧸ (L.restrictScalars k)) :=
    { AddEquiv.refl _ with map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq]
  have hsum := Submodule.finrank_quotient_add_finrank (L.restrictScalars k)
  have hL : Module.finrank k (L.restrictScalars k) = 1 := finrank_upperTriangularLine k
  rw [hL, Module.finrank_fin_fun] at hsum
  omega

/-- Over any field $k$, the lifted first coordinate line $L = k \cdot (1, 0)$ is a simple left
module over the upper-triangular subalgebra $T_2(k)$. -/
theorem isSimpleModule_upperTriangularLine :
    IsSimpleModule
      (PaperLib.Submodule.compatibleEndSubalgebra
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
      (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule := by
  let L0 : Submodule k (Fin 2 → k) := Submodule.span k {![(1 : k), 0]}
  let L := L0.toCompatibleEndSubmodule
  have : Nontrivial L :=
    Submodule.nontrivial_iff_ne_bot.mpr (toCompatibleEndSubmodule_span_fin_two_ne_bot k)
  rw [isSimpleModule_iff]
  refine ⟨fun U ↦ ?_⟩
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨⟨v, hvL⟩, hvU, hv0⟩ := U.ne_bot_iff.mp hbot
    have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (mem_toCompatibleEndSubmodule L0 v |>.mp hvL)
    have hc : c ≠ 0 := fun h ↦ hv_ne (by simp [h])
    have he0_mem : (⟨![(1 : k), 0], Submodule.mem_span_singleton_self _⟩ : L) ∈ U := by
      have hmem : c⁻¹ • (⟨c • ![(1 : k), 0], hvL⟩ : L) ∈ U :=
        (U.restrictScalars k).smul_mem c⁻¹ hvU
      convert hmem using 1
      ext i
      simp [inv_mul_cancel₀ hc]
    refine eq_top_iff.mpr fun ⟨w, hwL⟩ _ ↦ ?_
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp (mem_toCompatibleEndSubmodule L0 w |>.mp hwL)
    exact (U.restrictScalars k).smul_mem d he0_mem

/-- Over any field $k$, the quotient $k^2 / L$ by the lifted line $L = k \cdot (1, 0)$ is a simple
left module over the upper-triangular subalgebra $T_2(k)$. -/
theorem isSimpleModule_quotient_upperTriangularLine :
    IsSimpleModule
      (PaperLib.Submodule.compatibleEndSubalgebra
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
      ((Fin 2 → k) ⧸
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule) := by
  let L := (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule
  have hcov : L ⋖ ⊤ := by
    refine ⟨lt_top_iff_ne_top.mpr (toCompatibleEndSubmodule_span_fin_two_ne_top k),
      fun U hLU hUtop ↦ ?_⟩
    rcases eq_bot_or_eq_top_or_eq_upperTriangularLine U with rfl | rfl | hUL
    · exact not_lt_bot hLU
    · exact lt_irrefl ⊤ hUtop
    · exact hLU.ne hUL.symm
  exact isSimpleModule_iff_isCoatom.mpr (covBy_top_iff.mp hcov)

/-- Over any field $k$, the semisimplification $L \times (k^2 / L)$ of $k^2$ is a semisimple left
module over the upper-triangular subalgebra $T_2(k)$. -/
theorem isSemisimpleModule_upperTriangular_semisimplification :
    IsSemisimpleModule
      (PaperLib.Submodule.compatibleEndSubalgebra
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
      ((Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule ×
        ((Fin 2 → k) ⧸
          (Submodule.span k {![(1 : k), 0]} :
            Submodule k (Fin 2 → k)).toCompatibleEndSubmodule)) := by
  have := isSimpleModule_upperTriangularLine k
  have := isSimpleModule_quotient_upperTriangularLine k
  infer_instance

/-- Over any field $k$ (including characteristic zero), the $2$-dimensional upper-triangular module
$k^2$ is **not** $T_2(k)$-linearly isomorphic to its semisimple direct sum $L \times (k^2 / L)$. -/
theorem isEmpty_upperTriangular_linearEquiv_semisimplification :
    IsEmpty
      ((Fin 2 → k) ≃ₗ[PaperLib.Submodule.compatibleEndSubalgebra
          (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k))]
        ((Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule ×
          ((Fin 2 → k) ⧸
            (Submodule.span k {![(1 : k), 0]} :
              Submodule k (Fin 2 → k)).toCompatibleEndSubmodule))) :=
  ⟨fun e ↦ not_isSemisimpleModule_upperTriangular k
    (e.isSemisimpleModule_iff.mpr (isSemisimpleModule_upperTriangular_semisimplification k))⟩

/-- Over any field $k$, $k^2$ and its semisimplification $L \times (k^2 / L)$ have identical
Jordan–Hölder multiplicities at every $T_2(k)$-module $S$. -/
theorem jordanHolderMultiplicity_upperTriangular_eq_semisimplification
    (S : Type*) [AddCommGroup S]
    [Module
      (PaperLib.Submodule.compatibleEndSubalgebra
        (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
      S] :
    TauCeti.jordanHolderMultiplicity
        (PaperLib.Submodule.compatibleEndSubalgebra
          (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
        (Fin 2 → k) S =
      TauCeti.jordanHolderMultiplicity
        (PaperLib.Submodule.compatibleEndSubalgebra
          (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
        ((Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule ×
          ((Fin 2 → k) ⧸
            (Submodule.span k {![(1 : k), 0]} :
              Submodule k (Fin 2 → k)).toCompatibleEndSubmodule)) S := by
  rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient
      (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule,
    ← TauCeti.jordanHolderMultiplicity_prod]

end UpperTriangularSemisimplification

end Submodule

namespace Module

section FieldMultiplicity

variable (k : Type*) [Field k]

/-- Over any field $k$, the Jordan–Hölder multiplicity of the $1$-dimensional regular $k$-module
$k$ in itself is $1$. -/
@[simp]
theorem jordanHolderMultiplicity_self :
    TauCeti.jordanHolderMultiplicity k k k = 1 :=
  TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv k
    (LinearEquiv.refl k k)

/-- Over any field $k$ and $n \in \mathbb{N}$, the Jordan–Hölder multiplicity of the $1$-dimensional
regular $k$-module $k$ in $k^n = (\mathrm{Fin}\,n \to k)$ equals $n$. -/
theorem jordanHolderMultiplicity_fin_fun_self (n : ℕ) :
    TauCeti.jordanHolderMultiplicity k (Fin n → k) k = n := by
  simp

/-- Over any field $k$, the Jordan–Hölder multiplicity of $k$ in the zero $k$-module `PUnit`
vanishes. -/
@[simp]
theorem jordanHolderMultiplicity_punit_self :
    TauCeti.jordanHolderMultiplicity k PUnit k = 0 :=
  TauCeti.jordanHolderMultiplicity_eq_zero_of_subsingleton k

end FieldMultiplicity

end Module

end
