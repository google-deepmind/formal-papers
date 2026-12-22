module

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.Algebra.Order.QuadraticModule.RealRadical
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Tactic.TFAE
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The Real Spectrum of a Commutative Ring: Prime Cones, Harrison Topology, and Functoriality

This module introduces the real spectrum `PaperLib.RealSpectrum R` ($\mathrm{Sper}(R)$) of a
commutative ring $R$ as the bundled type of prime cones (ring orderings $\alpha \subseteq R$
satisfying `Subsemiring.IsOrdering`), equips `PaperLib.RealSpectrum R` with its prime-cone
inclusion partial order, support map
`PaperLib.RealSpectrum.support : RealSpectrum R → PrimeSpectrum R`,
characterizations of semireal and formally real rings, strict positivity / nonnegativity / real
zero loci, Harrison (spectral) topology, specialization order equivalence, contravariant
functoriality `PaperLib.RealSpectrum.comap` along ring homomorphisms, ordered-domain canonical
points `PaperLib.RealSpectrum.ofLinearOrder`, and prime-ring witnesses on $\mathbb{Z}$,
$\mathbb{Q}$, and $\mathbb{Z}/2\mathbb{Z}$.

## Main definitions

- `PaperLib.RealSpectrum`, `PaperLib.RealSpectrum.supportIdeal`, `PaperLib.RealSpectrum.support`:
  bundled prime-cone carrier with `SetLike`, `SubsemiringClass`, inclusion `PartialOrder`,
  `equivSubtype`, prime and real support ideal, and support map to `PrimeSpectrum R`.
- `PaperLib.RealSpectrum.posLocus`, `PaperLib.RealSpectrum.basicOpen`,
  `PaperLib.RealSpectrum.nonnegLocus`, `PaperLib.RealSpectrum.zeroLocus`,
  `PaperLib.RealSpectrum.instTopologicalSpace`, `PaperLib.RealSpectrum.comap`,
  `PaperLib.RealSpectrum.comapEquiv`, `PaperLib.RealSpectrum.homeomorphOfRingEquiv`,
  `PaperLib.RealSpectrum.ofLinearOrder`, `PaperLib.RealSpectrum.ofRingHom`: loci, Harrison
  topology, contravariant functoriality, and canonical points from ordered rings.

## Main results

- `PaperLib.RealSpectrum.nonempty_iff_isSemireal`,
  `PaperLib.RealSpectrum.instIsEmptyOfSubsingleton`,
  `PaperLib.RealSpectrum.isFormallyReal_iff_isReal_bot`,
  `PaperLib.RealSpectrum.iInf_supportIdeal_eq_realRadical_bot`,
  `PaperLib.RealSpectrum.isFormallyReal_iff_iInf_supportIdeal_eq_bot`,
  `PaperLib.RealSpectrum.tfae_isFormallyReal`: nonemptiness criterion via `IsSemireal R` and
  three-way characterization of `IsFormallyReal R`.
- `PaperLib.RealSpectrum.isTopologicalBasis_range_basicOpen`,
  `PaperLib.RealSpectrum.continuous_support`, `PaperLib.RealSpectrum.specializes_iff_le`,
  `PaperLib.RealSpectrum.instT0Space`, `PaperLib.RealSpectrum.continuous_comap`: Harrison
  topological basis, continuity of `support` and `comap`, specialization order
  $\alpha \leadsto \beta \iff \alpha \le \beta$, and $T_0$ separation.
- `PaperLib.RealSpectrum.instUniqueInt`, `PaperLib.RealSpectrum.instUniqueRat`,
  `PaperLib.RealSpectrum.instIsEmptyZModTwo`: prime-ring witnesses on $\mathbb{Z}$, $\mathbb{Q}$,
  and $\mathbb{Z}/2\mathbb{Z}$.

## References

- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998.
  DOI: `10.1007/978-3-662-03718-8`.
- M. Coste and M.-F. Roy, *La topologie du spectre réel*, Contemporary Mathematics **8** (1982),
  27–59. DOI: `10.1090/conm/008/653174`.
- M. Marshall, *Positive Polynomials and Sums of Squares*, AMS, 2008.
  DOI: `10.1090/surv/146`.
- N. Jacobson, *Basic Algebra II*, W. H. Freeman, 1989. ISBN: `0-7167-1933-9`.
* Jakob Cimprič, *Semiprime and real submodules of arbitrary modules are intersections of prime
  and real prime submodules*, arXiv:2610.15869 (2026) (source licensed under CC BY 4.0).
-/

public section
open scoped Pointwise

open TopologicalSpace Topology

namespace PaperLib

/-- The *real spectrum* $\mathrm{Sper}(R)$ of a commutative ring $R$ is the type of all prime cones
(ring orderings) $\alpha \subseteq R$. -/
structure RealSpectrum (R : Type*) [CommRing R] where
  /-- The underlying subsemiring of a prime cone $\alpha \in \mathrm{Sper}(R)$. -/
  asSubsemiring : Subsemiring R
  /-- Proof that `asSubsemiring` is a ring ordering (`Subsemiring.IsOrdering`). -/
  isOrdering : asSubsemiring.IsOrdering

namespace RealSpectrum

section CarrierAndOrder

variable {R : Type*} [CommRing R]

/-- `SetLike` instance viewing a point $\alpha \in \mathrm{Sper}(R)$ as its prime cone in $R$. -/
instance instSetLike : SetLike (RealSpectrum R) R where
  coe α := (α.asSubsemiring : Set R)
  coe_injective α β h := by
    cases α
    cases β
    congr
    exact SetLike.ext' h

/-- Two prime cones in `RealSpectrum R` are equal iff they contain the same elements of $R$. -/
@[ext]
theorem ext {α β : RealSpectrum R} (h : ∀ a : R, a ∈ α ↔ a ∈ β) : α = β :=
  SetLike.ext h

/-- `SubsemiringClass` instance making every point $\alpha \in \mathrm{Sper}(R)$ closed under $0$,
$1$, $+$, and $*$. -/
instance instSubsemiringClass : SubsemiringClass (RealSpectrum R) R where
  zero_mem α := α.asSubsemiring.zero_mem
  one_mem α := α.asSubsemiring.one_mem
  add_mem {α} := α.asSubsemiring.add_mem
  mul_mem {α} := α.asSubsemiring.mul_mem

/-- Coercion from `RealSpectrum R` to `Subsemiring R`. -/
instance instCoeOutSubsemiring : CoeOut (RealSpectrum R) (Subsemiring R) :=
  ⟨asSubsemiring⟩

@[simp, grind =]
theorem mem_asSubsemiring {α : RealSpectrum R} {a : R} : a ∈ α.asSubsemiring ↔ a ∈ α :=
  Iff.rfl

@[simp]
theorem coe_asSubsemiring (α : RealSpectrum R) : (α.asSubsemiring : Set R) = (α : Set R) :=
  rfl

@[simp, grind =]
theorem mem_mk (P : Subsemiring R) (hP : P.IsOrdering) (a : R) :
    a ∈ (⟨P, hP⟩ : RealSpectrum R) ↔ a ∈ P :=
  Iff.rfl

/-- Two points of `RealSpectrum R` are equal iff they contain the same elements of $R$. -/
theorem ext_iff_mem {α β : RealSpectrum R} : α = β ↔ ∀ a : R, a ∈ α ↔ a ∈ β :=
  SetLike.ext_iff

/-- Every prime cone $\alpha \in \mathrm{Sper}(R)$ is a ring preordering. -/
theorem isPreordering (α : RealSpectrum R) : α.asSubsemiring.IsPreordering :=
  α.isOrdering.isPreordering

/-- Every prime cone $\alpha \in \mathrm{Sper}(R)$ spans $R$ ($\alpha \cup -\alpha = R$). -/
theorem isSpanning (α : RealSpectrum R) : α.asSubsemiring.IsSpanning :=
  α.isOrdering.isSpanning

/-- Properness of a prime cone: $-1 \notin \alpha$. -/
@[simp]
theorem neg_one_notMem (α : RealSpectrum R) : (-1 : R) ∉ α :=
  α.isPreordering.neg_one_notMem

/-- Totality of a prime cone: for every $a \in R$, either $a \in \alpha$ or $-a \in \alpha$. -/
theorem mem_or_neg_mem (α : RealSpectrum R) (a : R) : a ∈ α ∨ -a ∈ α :=
  Subsemiring.isSpanning_def.mp α.isSpanning a

/-- Every square in $R$ belongs to every prime cone $\alpha \in \mathrm{Sper}(R)$. -/
theorem mem_of_isSquare (α : RealSpectrum R) {a : R} (ha : IsSquare a) : a ∈ α :=
  α.isPreordering.mem_of_isSquare ha

@[simp]
theorem mul_self_mem (α : RealSpectrum R) (a : R) : a * a ∈ α :=
  α.isPreordering.mul_self_mem a

@[simp]
theorem sq_mem (α : RealSpectrum R) (a : R) : a ^ 2 ∈ α :=
  α.isPreordering.pow_two_mem a

/-- Every sum of squares in $R$ belongs to every prime cone $\alpha \in \mathrm{Sper}(R)$. -/
theorem mem_of_isSumSq (α : RealSpectrum R) {s : R} (hs : IsSumSq s) : s ∈ α :=
  α.isPreordering.mem_of_isSumSq hs

/-- Every prime cone contains `Subsemiring.sumSq R`. -/
theorem sumSq_le (α : RealSpectrum R) : Subsemiring.sumSq R ≤ α.asSubsemiring :=
  α.isPreordering.sumSq_le

/-- Multiplicative sign rule for prime cones: if $-(a b) \in \alpha$, then $a \in \alpha$ or
$b \in \alpha$. -/
theorem mem_or_mem_of_neg_mul_mem (α : RealSpectrum R) {a b : R} (h : -(a * b) ∈ α) :
    a ∈ α ∨ b ∈ α :=
  (α.isPreordering.isOrdering_iff.mp α.isOrdering) a b h

/-- Inclusion partial order on `RealSpectrum R`: $\alpha \le \beta \iff \alpha \subseteq \beta$. -/
instance instPartialOrder : PartialOrder (RealSpectrum R) :=
  PartialOrder.ofSetLike (RealSpectrum R)

theorem le_def {α β : RealSpectrum R} : α ≤ β ↔ (α : Set R) ⊆ (β : Set R) :=
  Iff.rfl

@[simp]
theorem asSubsemiring_le_asSubsemiring {α β : RealSpectrum R} :
    α.asSubsemiring ≤ β.asSubsemiring ↔ α ≤ β :=
  Iff.rfl

@[simp]
theorem asSubsemiring_lt_asSubsemiring {α β : RealSpectrum R} :
    α.asSubsemiring < β.asSubsemiring ↔ α < β :=
  Iff.rfl

variable (R) in
/-- Order isomorphism between `RealSpectrum R` and `{P : Subsemiring R // P.IsOrdering}`. -/
def equivSubtype : RealSpectrum R ≃o {P : Subsemiring R // P.IsOrdering} where
  toFun α := ⟨α.asSubsemiring, α.isOrdering⟩
  invFun P := ⟨P.val, P.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem equivSubtype_apply (α : RealSpectrum R) :
    equivSubtype R α = ⟨α.asSubsemiring, α.isOrdering⟩ := by
  rfl

@[simp]
theorem equivSubtype_symm_apply (P : {P : Subsemiring R // P.IsOrdering}) :
    (equivSubtype R).symm P = ⟨P.val, P.property⟩ := by
  rfl

end CarrierAndOrder

section SupportAndSemireal

variable {R : Type*} [CommRing R]

/-- The *support ideal* $\mathrm{supp}(\alpha) = \alpha \cap (-\alpha)$ of a point
$\alpha \in \mathrm{Sper}(R)$. -/
def supportIdeal (α : RealSpectrum R) : Ideal R :=
  α.asSubsemiring.supportIdeal α.isSpanning

theorem supportIdeal_def (α : RealSpectrum R) :
    α.supportIdeal = α.asSubsemiring.supportIdeal α.isSpanning := by
  rfl

@[simp, grind =]
theorem mem_supportIdeal_iff {α : RealSpectrum R} {a : R} :
    a ∈ α.supportIdeal ↔ a ∈ α ∧ -a ∈ α :=
  (Subsemiring.mem_supportIdeal α.isSpanning).trans Subsemiring.mem_support

/-- The support ideal $\mathrm{supp}(\alpha)$ of any $\alpha \in \mathrm{Sper}(R)$ is prime. -/
instance isPrime_supportIdeal (α : RealSpectrum R) : α.supportIdeal.IsPrime :=
  α.isOrdering.isPrime_supportIdeal

/-- The support ideal $\mathrm{supp}(\alpha)$ of any $\alpha \in \mathrm{Sper}(R)$ is real. -/
theorem isReal_supportIdeal (α : RealSpectrum R) : α.supportIdeal.IsReal :=
  α.isOrdering.isReal_supportIdeal

/-- Every element of $\mathrm{supp}(\alpha)$ lies in $\alpha$. -/
theorem supportIdeal_subset (α : RealSpectrum R) : (α.supportIdeal : Set R) ⊆ (α : Set R) :=
  fun _ ha ↦ (mem_supportIdeal_iff.mp ha).1

/-- Properness of the support ideal: $1 \notin \mathrm{supp}(\alpha)$. -/
theorem one_notMem_supportIdeal (α : RealSpectrum R) : (1 : R) ∉ α.supportIdeal :=
  fun h ↦ α.neg_one_notMem (mem_supportIdeal_iff.mp h).2

/-- Exclusion from $\alpha$ is equivalent to $-a \in \alpha$ together with
$a \notin \mathrm{supp}(\alpha)$. -/
theorem notMem_iff {α : RealSpectrum R} {a : R} :
    a ∉ α ↔ -a ∈ α ∧ a ∉ α.supportIdeal :=
  ⟨fun ha ↦ ⟨(α.mem_or_neg_mem a).resolve_left ha, fun hs ↦ ha (mem_supportIdeal_iff.mp hs).1⟩,
    fun ⟨_, hs⟩ ha ↦ hs (mem_supportIdeal_iff.mpr ⟨ha, ‹-a ∈ α›⟩)⟩

/-- Monotonicity of `supportIdeal` with respect to prime-cone inclusion. -/
theorem supportIdeal_mono {α β : RealSpectrum R} (h : α ≤ β) :
    α.supportIdeal ≤ β.supportIdeal :=
  fun _ ha ↦ mem_supportIdeal_iff.mpr
    ⟨h (mem_supportIdeal_iff.mp ha).1, h (mem_supportIdeal_iff.mp ha).2⟩

/-- The *support map* $\mathrm{supp} : \mathrm{Sper}(R) \to \mathrm{Spec}(R)$ sending
$\alpha \mapsto \mathrm{supp}(\alpha)$. -/
def support (α : RealSpectrum R) : PrimeSpectrum R :=
  ⟨α.supportIdeal, α.isPrime_supportIdeal⟩

theorem support_def (α : RealSpectrum R) :
    α.support = ⟨α.supportIdeal, α.isPrime_supportIdeal⟩ := by
  rfl

@[simp]
theorem asIdeal_support (α : RealSpectrum R) : α.support.asIdeal = α.supportIdeal := by
  rfl

theorem mem_asIdeal_support_iff {α : RealSpectrum R} {a : R} :
    a ∈ α.support.asIdeal ↔ a ∈ α ∧ -a ∈ α :=
  mem_supportIdeal_iff

/-- `RealSpectrum.support` is monotone from prime-cone inclusion to ideal inclusion. -/
theorem support_monotone : Monotone (support (R := R)) :=
  fun _ _ h ↦ supportIdeal_mono h

/-- `RealSpectrum R` is nonempty if and only if $R$ is semireal (`IsSemireal R`). -/
theorem nonempty_iff_isSemireal : Nonempty (RealSpectrum R) ↔ IsSemireal R := by
  rw [isSemireal_iff_not_isSumSq_neg_one, ← Subsemiring.mem_sumSq,
    ← Subsemiring.forall_not_isOrdering_iff_neg_one_mem le_rfl]
  push Not
  exact ⟨fun ⟨α⟩ ↦ ⟨α.asSubsemiring, α.sumSq_le, α.isOrdering⟩,
    fun ⟨P, _, hP⟩ ↦ ⟨⟨P, hP⟩⟩⟩

/-- Over a subsingleton ring ($0 = 1$), the real spectrum is empty. -/
instance instIsEmptyOfSubsingleton [Subsingleton R] : IsEmpty (RealSpectrum R) :=
  ⟨fun α ↦ α.neg_one_notMem (Subsingleton.elim (-1 : R) 0 ▸ zero_mem α)⟩

/-- A commutative ring $R$ is formally real (`IsFormallyReal R`) if and only if `(⊥ : Ideal R)` is
a real ideal (`(⊥ : Ideal R).IsReal`). -/
theorem isFormallyReal_iff_isReal_bot : IsFormallyReal R ↔ (⊥ : Ideal R).IsReal := by
  refine ⟨fun h a s hs has ↦ ?_, fun h ↦ ?_⟩
  · have := h
    rw [Ideal.mem_bot] at has ⊢
    have ha2 : a ^ 2 = 0 := IsFormallyReal.eq_zero_of_add_right (IsSquare.sq a).isSumSq hs has
    exact IsReduced.eq_zero a ⟨2, ha2⟩
  · exact IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs has ↦
      Ideal.mem_bot.mp (h hs (Ideal.mem_bot.mpr (by simpa [sq] using has)))

/-- The intersection of `α.supportIdeal` over all $\alpha \in \mathrm{Sper}(R)$ equals the real
radical `(⊥ : Ideal R).realRadical`. -/
theorem iInf_supportIdeal_eq_realRadical_bot :
    (⨅ α : RealSpectrum R, α.supportIdeal) = (⊥ : Ideal R).realRadical := by
  rw [← Ideal.sInf_supportIdeal_eq_realRadical (⊥ : Ideal R)]
  refine le_antisymm (le_sInf ?_) (sInf_le_sInf ?_)
  · rintro J ⟨P, hP, -, rfl⟩
    exact iInf_le (fun α : RealSpectrum R ↦ α.supportIdeal) ⟨P, hP⟩
  · rintro J ⟨α, rfl⟩
    exact ⟨α.asSubsemiring, α.isOrdering, by simp, rfl⟩

/-- A commutative ring $R$ is formally real if and only if
$\bigcap_{\alpha \in \mathrm{Sper}(R)} \mathrm{supp}(\alpha) = (0)$. -/
theorem isFormallyReal_iff_iInf_supportIdeal_eq_bot :
    IsFormallyReal R ↔ (⨅ α : RealSpectrum R, α.supportIdeal) = ⊥ := by
  rw [isFormallyReal_iff_isReal_bot, Ideal.isReal_iff_realRadical_eq_self,
    ← iInf_supportIdeal_eq_realRadical_bot]

variable (R) in
/-- Three-way equivalence characterizing formally real commutative rings via `(⊥ : Ideal R).IsReal`
and vanishing of $\bigcap_{\alpha \in \mathrm{Sper}(R)} \mathrm{supp}(\alpha)$. -/
theorem tfae_isFormallyReal :
    List.TFAE [IsFormallyReal R, (⊥ : Ideal R).IsReal,
      (⨅ α : RealSpectrum R, α.supportIdeal) = ⊥] := by
  tfae_have 1 ↔ 2 := isFormallyReal_iff_isReal_bot
  tfae_have 1 ↔ 3 := isFormallyReal_iff_iInf_supportIdeal_eq_bot
  tfae_finish

end SupportAndSemireal

section LociAndTopology

variable {R : Type*} [CommRing R]

/-- The *strict positivity locus*
$\mathcal{P}(f) = \{\alpha \in \mathrm{Sper}(R) \mid -f \notin \alpha\}$. -/
def posLocus (f : R) : Set (RealSpectrum R) :=
  {α : RealSpectrum R | -f ∉ α}

theorem posLocus_def (f : R) : posLocus f = {α : RealSpectrum R | -f ∉ α} := by
  rfl

@[simp, grind =]
theorem mem_posLocus_iff {f : R} {α : RealSpectrum R} : α ∈ posLocus f ↔ -f ∉ α :=
  Iff.rfl

/-- $\alpha \in \mathcal{P}(f)$ iff $f \in \alpha$ and $f \notin \mathrm{supp}(\alpha)$. -/
theorem mem_posLocus_iff_mem_and_notMem_supportIdeal {f : R} {α : RealSpectrum R} :
    α ∈ posLocus f ↔ f ∈ α ∧ f ∉ α.supportIdeal := by
  rw [mem_posLocus_iff, notMem_iff, neg_neg, Ideal.neg_mem_iff]

/-- If $\alpha \in \mathcal{P}(f)$, then $f \in \alpha$. -/
theorem mem_of_mem_posLocus {f : R} {α : RealSpectrum R} (h : α ∈ posLocus f) : f ∈ α :=
  (mem_posLocus_iff_mem_and_notMem_supportIdeal.mp h).1

/-- If $\alpha \in \mathcal{P}(f)$, then $f \notin \mathrm{supp}(\alpha)$. -/
theorem notMem_supportIdeal_of_mem_posLocus {f : R} {α : RealSpectrum R} (h : α ∈ posLocus f) :
    f ∉ α.supportIdeal :=
  (mem_posLocus_iff_mem_and_notMem_supportIdeal.mp h).2

@[simp]
theorem posLocus_one : posLocus (1 : R) = Set.univ :=
  Set.eq_univ_of_forall fun α ↦ α.neg_one_notMem

@[simp]
theorem posLocus_zero : posLocus (0 : R) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ↦ by simp

@[simp]
theorem posLocus_neg_one : posLocus (-1 : R) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ↦ by simp

/-- Opposite strict positivity loci $\mathcal{P}(f)$ and $\mathcal{P}(-f)$ are disjoint. -/
theorem disjoint_posLocus_neg (f : R) : Disjoint (posLocus f) (posLocus (-f)) :=
  Set.disjoint_left.mpr fun α hf hnf ↦
    (α.mem_or_neg_mem f).elim (fun h ↦ hnf (by simpa using h)) hf

@[simp]
theorem posLocus_inter_neg (f : R) : posLocus f ∩ posLocus (-f) = ∅ :=
  (disjoint_posLocus_neg f).eq_bot

/-- Sign decomposition of a product:
$\mathcal{P}(f g) = (\mathcal{P}(f) \cap \mathcal{P}(g))
\cup (\mathcal{P}(-f) \cap \mathcal{P}(-g))$. -/
theorem posLocus_mul (f g : R) :
    posLocus (f * g) = (posLocus f ∩ posLocus g) ∪ (posLocus (-f) ∩ posLocus (-g)) := by
  ext α
  simp only [Set.mem_union, Set.mem_inter_iff, mem_posLocus_iff_mem_and_notMem_supportIdeal,
    α.isPrime_supportIdeal.mul_mem_iff_mem_or_mem, not_or, Ideal.neg_mem_iff]
  refine ⟨fun ⟨hfg, hf_supp, hg_supp⟩ ↦ ?_, ?_⟩
  · rcases α.mem_or_neg_mem f with hf | hnf
    · rcases α.mem_or_neg_mem g with hg | hng
      · exact Or.inl ⟨⟨hf, hf_supp⟩, ⟨hg, hg_supp⟩⟩
      · exfalso
        exact (not_or.mpr ⟨hf_supp, hg_supp⟩) (α.isPrime_supportIdeal.mem_or_mem
          (mem_supportIdeal_iff.mpr ⟨hfg, by simpa [mul_neg] using mul_mem hf hng⟩))
    · rcases α.mem_or_neg_mem g with hg | hng
      · exfalso
        exact (not_or.mpr ⟨hf_supp, hg_supp⟩) (α.isPrime_supportIdeal.mem_or_mem
          (mem_supportIdeal_iff.mpr ⟨hfg, by simpa [neg_mul] using mul_mem hnf hg⟩))
      · exact Or.inr ⟨⟨hnf, hf_supp⟩, ⟨hng, hg_supp⟩⟩
  · rintro (⟨⟨hf, hf_supp⟩, ⟨hg, hg_supp⟩⟩ | ⟨⟨hnf, hf_supp⟩, ⟨hng, hg_supp⟩⟩)
    · exact ⟨mul_mem hf hg, hf_supp, hg_supp⟩
    · exact ⟨by simpa using mul_mem hnf hng, hf_supp, hg_supp⟩

/-- $\mathcal{P}(f^2) = \mathcal{P}(f) \cup \mathcal{P}(-f)$. -/
theorem posLocus_sq (f : R) : posLocus (f ^ 2) = posLocus f ∪ posLocus (-f) := by
  rw [sq, posLocus_mul, Set.inter_self, Set.inter_self]

/-- Preimage of a Zariski basic open $D(f)$ along `support` equals $\mathcal{P}(f^2)$. -/
theorem support_preimage_basicOpen (f : R) :
    support ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) = posLocus (f ^ 2) := by
  ext α
  rw [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, asIdeal_support,
    mem_posLocus_iff_mem_and_notMem_supportIdeal]
  exact ⟨fun hf ↦ ⟨α.sq_mem f, fun hs ↦ hf (α.isPrime_supportIdeal.mem_of_pow_mem 2 hs)⟩,
    fun ⟨_, hs⟩ hf ↦ hs (sq f ▸ α.supportIdeal.mul_mem_left f hf)⟩

/-- The *basic Harrison open* $\mathcal{U}(s) = \bigcap_{f \in s} \mathcal{P}(f)$ associated to a
finite set $s \subseteq R$. -/
def basicOpen (s : Finset R) : Set (RealSpectrum R) :=
  {α : RealSpectrum R | ∀ f ∈ s, -f ∉ α}

theorem basicOpen_def (s : Finset R) :
    basicOpen s = {α : RealSpectrum R | ∀ f ∈ s, -f ∉ α} := by
  rfl

@[grind =]
theorem mem_basicOpen_iff {s : Finset R} {α : RealSpectrum R} :
    α ∈ basicOpen s ↔ ∀ f ∈ s, -f ∉ α :=
  Iff.rfl

@[simp]
theorem basicOpen_empty : basicOpen (∅ : Finset R) = Set.univ := by
  ext; simp [mem_basicOpen_iff]

@[simp]
theorem basicOpen_singleton (f : R) : basicOpen ({f} : Finset R) = posLocus f := by
  ext; simp [mem_basicOpen_iff]

/-- Every basic Harrison open $\mathcal{U}(s)$ equals the finite intersection
$\bigcap_{f \in s} \mathcal{P}(f)$. -/
theorem basicOpen_eq_biInter (s : Finset R) : basicOpen s = ⋂ f ∈ s, posLocus f := by
  ext; simp [mem_basicOpen_iff]

/-- The basic Harrison open of a finite union $s_1 \cup s_2$ is the intersection
$\mathcal{U}(s_1) \cap \mathcal{U}(s_2)$. -/
theorem basicOpen_union [DecidableEq R] (s₁ s₂ : Finset R) :
    basicOpen (s₁ ∪ s₂) = basicOpen s₁ ∩ basicOpen s₂ := by
  ext; simp [mem_basicOpen_iff, or_imp, forall_and]

/-- Choice-free finite-intersection closure of `RealSpectrum.basicOpen` without
`[DecidableEq R]`. -/
theorem exists_basicOpen_eq_inter (s₁ s₂ : Finset R) :
    ∃ s₃ : Finset R, (s₃ : Set R) = (s₁ : Set R) ∪ (s₂ : Set R) ∧
      basicOpen s₁ ∩ basicOpen s₂ = basicOpen s₃ := by
  classical
  exact ⟨s₁ ∪ s₂, Finset.coe_union s₁ s₂, (basicOpen_union s₁ s₂).symm⟩

/-- The *nonnegativity locus*
$\mathcal{W}(S) = \{\alpha \in \mathrm{Sper}(R) \mid S \subseteq \alpha\}$. -/
def nonnegLocus (S : Set R) : Set (RealSpectrum R) :=
  {α : RealSpectrum R | S ⊆ (α : Set R)}

theorem nonnegLocus_def (S : Set R) :
    nonnegLocus S = {α : RealSpectrum R | S ⊆ (α : Set R)} := by
  rfl

@[simp, grind =]
theorem mem_nonnegLocus_iff {S : Set R} {α : RealSpectrum R} :
    α ∈ nonnegLocus S ↔ S ⊆ (α : Set R) :=
  Iff.rfl

@[simp]
theorem nonnegLocus_empty : nonnegLocus (∅ : Set R) = Set.univ := by
  ext; simp

@[simp]
theorem nonnegLocus_union (S₁ S₂ : Set R) :
    nonnegLocus (S₁ ∪ S₂) = nonnegLocus S₁ ∩ nonnegLocus S₂ := by
  ext; simp [Set.union_subset_iff]

/-- The nonnegativity locus of a singleton $\{f\}$ is the complement of $\mathcal{P}(-f)$. -/
theorem nonnegLocus_singleton (f : R) : nonnegLocus ({f} : Set R) = (posLocus (-f))ᶜ := by
  ext α
  simp [Set.singleton_subset_iff]

/-- Antitonicity of `RealSpectrum.nonnegLocus` with respect to subset inclusion. -/
theorem nonnegLocus_anti {S₁ S₂ : Set R} (h : S₁ ⊆ S₂) : nonnegLocus S₂ ⊆ nonnegLocus S₁ :=
  fun _ hα ↦ h.trans hα

/-- `nonnegLocus G` is unchanged upon replacing `G` by `Subsemiring.preorderingClosure G`. -/
@[simp]
theorem nonnegLocus_preorderingClosure (G : Set R) :
    nonnegLocus (Subsemiring.preorderingClosure G : Set R) = nonnegLocus G := by
  ext α
  simp only [mem_nonnegLocus_iff]
  exact ⟨fun h ↦ (Subsemiring.subset_preorderingClosure G).trans h,
    fun h ↦ (Subsemiring.preorderingClosure_le_iff (S := α.asSubsemiring)).mpr ⟨α.sumSq_le, h⟩⟩

/-- The *real zero locus*
$\mathcal{Z}(S) = \{\alpha \in \mathrm{Sper}(R) \mid S \subseteq \mathrm{supp}(\alpha)\}$. -/
def zeroLocus (S : Set R) : Set (RealSpectrum R) :=
  {α : RealSpectrum R | S ⊆ (α.supportIdeal : Set R)}

theorem zeroLocus_def (S : Set R) :
    zeroLocus S = {α : RealSpectrum R | S ⊆ (α.supportIdeal : Set R)} := by
  rfl

@[simp, grind =]
theorem mem_zeroLocus_iff {S : Set R} {α : RealSpectrum R} :
    α ∈ zeroLocus S ↔ S ⊆ (α.supportIdeal : Set R) :=
  Iff.rfl

@[simp]
theorem zeroLocus_empty : zeroLocus (∅ : Set R) = Set.univ := by
  ext; simp

@[simp]
theorem zeroLocus_union (S₁ S₂ : Set R) :
    zeroLocus (S₁ ∪ S₂) = zeroLocus S₁ ∩ zeroLocus S₂ := by
  ext; simp [Set.union_subset_iff]

@[simp]
theorem zeroLocus_span (S : Set R) : zeroLocus (Ideal.span S : Set R) = zeroLocus S := by
  ext α
  simp [Ideal.span_le]

/-- The real zero locus $\mathcal{Z}(S)$ is the preimage of the Zariski closed set
`PrimeSpectrum.zeroLocus S` under `RealSpectrum.support`. -/
theorem zeroLocus_eq_preimage_support (S : Set R) :
    zeroLocus S = support ⁻¹' PrimeSpectrum.zeroLocus S := by
  rfl

/-- The real zero locus of a singleton $\{f\}$ is the intersection
$\mathcal{W}(\{f\}) \cap \mathcal{W}(\{-f\})$. -/
theorem zeroLocus_singleton (f : R) :
    zeroLocus ({f} : Set R) = nonnegLocus {f} ∩ nonnegLocus {-f} := by
  ext α
  simp [Set.singleton_subset_iff, mem_supportIdeal_iff]

/-- Antitonicity of `RealSpectrum.zeroLocus` with respect to subset inclusion. -/
theorem zeroLocus_anti {S₁ S₂ : Set R} (h : S₁ ⊆ S₂) : zeroLocus S₂ ⊆ zeroLocus S₁ :=
  fun _ hα ↦ h.trans hα

/-- The *Harrison topology* (or *spectral topology*) on `RealSpectrum R`, generated by the strict
positivity loci $\{\mathcal{P}(f) \mid f \in R\}$. -/
instance instTopologicalSpace : TopologicalSpace (RealSpectrum R) :=
  TopologicalSpace.generateFrom (Set.range (posLocus (R := R)))

/-- Explicit presentation of `RealSpectrum.instTopologicalSpace` as the topology generated by
`Set.range (posLocus (R := R))`. -/
theorem instTopologicalSpace_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (RealSpectrum R)) =
      TopologicalSpace.generateFrom (Set.range (posLocus (R := R))) :=
  rfl

/-- Every strict positivity locus $\mathcal{P}(f)$ is open in the Harrison topology. -/
@[simp]
theorem isOpen_posLocus (f : R) : IsOpen (posLocus f) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, rfl⟩

/-- The finite-intersection family `Set.range (basicOpen (R := R))` forms a topological basis of
the Harrison topology on `RealSpectrum R`. -/
theorem isTopologicalBasis_range_basicOpen :
    IsTopologicalBasis (Set.range (basicOpen (R := R))) where
  exists_subset_inter := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ α hα
    obtain ⟨s₃, -, h_eq⟩ := exists_basicOpen_eq_inter s₁ s₂
    exact ⟨basicOpen s₃, ⟨s₃, rfl⟩, h_eq ▸ hα, h_eq.symm.subset⟩
  sUnion_eq := Set.eq_univ_of_forall fun α ↦
    Set.mem_sUnion.mpr ⟨basicOpen ∅, ⟨∅, rfl⟩, by simp⟩
  eq_generateFrom := by
    refine le_antisymm ?_ ?_
    · refine le_generateFrom ?_
      rintro _ ⟨s, rfl⟩
      rw [basicOpen_eq_biInter]
      exact isOpen_biInter_finset fun f _ ↦ isOpen_posLocus f
    · refine TopologicalSpace.generateFrom_anti ?_
      rintro _ ⟨f, rfl⟩
      let sf : Finset R := {f}
      exact ⟨sf, basicOpen_singleton f⟩

/-- Every basic Harrison open $\mathcal{U}(s)$ ($s : \mathrm{Finset}\ R$) is open. -/
@[simp]
theorem isOpen_basicOpen (s : Finset R) : IsOpen (basicOpen s) :=
  isTopologicalBasis_range_basicOpen.isOpen ⟨s, rfl⟩

/-- Every nonnegativity locus $\mathcal{W}(S)$ is closed in the Harrison topology. -/
theorem isClosed_nonnegLocus (S : Set R) : IsClosed (nonnegLocus S) := by
  have heq : nonnegLocus S = ⋂ f ∈ S, (posLocus (-f))ᶜ := by
    ext α
    simp [Set.subset_def]
  rw [heq]
  exact isClosed_biInter fun f _ ↦ (isOpen_posLocus (-f)).isClosed_compl

/-- Every real zero locus $\mathcal{Z}(S)$ is closed in the Harrison topology. -/
theorem isClosed_zeroLocus (S : Set R) : IsClosed (zeroLocus S) := by
  have heq : zeroLocus S = nonnegLocus S ∩ nonnegLocus (-S) := by
    ext α
    simp [Set.subset_def, mem_supportIdeal_iff, forall_and]
  rw [heq]
  exact (isClosed_nonnegLocus S).inter (isClosed_nonnegLocus (-S))

/-- The support map $\mathrm{supp} : \mathrm{Sper}(R) \to \mathrm{Spec}(R)$ is continuous from the
Harrison topology to the Zariski topology. -/
@[continuity, fun_prop]
theorem continuous_support : Continuous (support (R := R)) := by
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr ?_
  rintro _ ⟨f, rfl⟩
  rw [support_preimage_basicOpen]
  exact isOpen_posLocus (f ^ 2)

/-- Specialization $\alpha \leadsto \beta$ in the Harrison topology coincides with prime-cone
inclusion $\alpha \le \beta$ ($\alpha \subseteq \beta$). -/
@[simp, grind =]
theorem specializes_iff_le {α β : RealSpectrum R} : α ⤳ β ↔ α ≤ β := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h a ha ↦ ?_, fun h U hU hβU ↦ ?_⟩
  · by_contra haβ
    exact h (posLocus (-a)) (isOpen_posLocus (-a)) (by simpa using haβ) (by simpa using ha)
  · obtain ⟨_, ⟨s, rfl⟩, hβs, hsU⟩ :=
      isTopologicalBasis_range_basicOpen.exists_subset_of_mem_open hβU hU
    exact hsU fun f hf hn ↦ hβs f hf (h hn)

/-- Prime-cone inclusion $\alpha \le \beta$ is equivalent to specialization $\alpha \leadsto \beta$
in the Harrison topology. -/
theorem le_iff_specializes (α β : RealSpectrum R) : α ≤ β ↔ α ⤳ β :=
  specializes_iff_le.symm

/-- Prime-cone inclusion $\alpha \le \beta$ is equivalent to $\beta \in \overline{\{\alpha\}}$ in
the Harrison topology. -/
theorem le_iff_mem_closure (α β : RealSpectrum R) :
    α ≤ β ↔ β ∈ closure ({α} : Set (RealSpectrum R)) :=
  (le_iff_specializes α β).trans specializes_iff_mem_closure

/-- Closure of $\{\alpha\}$ in `RealSpectrum R` is $\{\beta \mid \alpha \le \beta\}$. -/
theorem closure_singleton_eq (α : RealSpectrum R) :
    closure ({α} : Set (RealSpectrum R)) = {β : RealSpectrum R | α ≤ β} :=
  Set.ext fun β ↦ (le_iff_mem_closure α β).symm

/-- Neighborhood filter map `nhds` as an order embedding into `Filter (RealSpectrum R)`. -/
def nhdsOrderEmbedding : RealSpectrum R ↪o Filter (RealSpectrum R) :=
  OrderEmbedding.ofMapLEIff nhds fun {_ _} ↦ specializes_iff_le

@[simp]
theorem nhdsOrderEmbedding_apply (α : RealSpectrum R) : nhdsOrderEmbedding α = 𝓝 α := by
  rfl

/-- `RealSpectrum R` is a $T_0$ topological space. -/
instance instT0Space : T0Space (RealSpectrum R) :=
  ⟨nhdsOrderEmbedding.inj'⟩

end LociAndTopology

section Comap

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Contravariant pullback $\mathrm{Sper}(\varphi) : \mathrm{Sper}(S) \to \mathrm{Sper}(R)$ of prime
cones along a ring homomorphism $\varphi : R \to+* S$. -/
def comap (φ : R →+* S) (β : RealSpectrum S) : RealSpectrum R where
  asSubsemiring := β.asSubsemiring.comap φ
  isOrdering := β.isOrdering.comap φ

theorem comap_def (φ : R →+* S) (β : RealSpectrum S) :
    comap φ β = ⟨β.asSubsemiring.comap φ, β.isOrdering.comap φ⟩ := by
  rfl

@[simp]
theorem asSubsemiring_comap (φ : R →+* S) (β : RealSpectrum S) :
    (comap φ β).asSubsemiring = β.asSubsemiring.comap φ := by
  rfl

@[simp, grind =]
theorem mem_comap_iff {φ : R →+* S} {β : RealSpectrum S} {a : R} :
    a ∈ comap φ β ↔ φ a ∈ β :=
  Iff.rfl

/-- `RealSpectrum.comap φ` is monotone with respect to prime-cone inclusion. -/
theorem comap_monotone (φ : R →+* S) : Monotone (comap φ) :=
  fun _ _ h _ ha ↦ h ha

@[simp]
theorem comap_id : comap (RingHom.id R) = id := by
  rfl

@[simp]
theorem comap_id_apply (α : RealSpectrum R) : comap (RingHom.id R) α = α := by
  rfl

@[simp]
theorem comap_comp (φ : R →+* S) (ψ : S →+* T) : comap (ψ.comp φ) = comap φ ∘ comap ψ := by
  rfl

theorem comap_comp_apply (φ : R →+* S) (ψ : S →+* T) (γ : RealSpectrum T) :
    comap (ψ.comp φ) γ = comap φ (comap ψ γ) := by
  rfl

@[simp]
theorem preimage_comap_posLocus (φ : R →+* S) (f : R) :
    comap φ ⁻¹' posLocus f = posLocus (φ f) := by
  ext β
  simp [mem_posLocus_iff]

@[simp]
theorem preimage_comap_nonnegLocus (φ : R →+* S) (A : Set R) :
    comap φ ⁻¹' nonnegLocus A = nonnegLocus (φ '' A) := by
  ext β
  simp only [Set.mem_preimage, mem_nonnegLocus_iff, Set.image_subset_iff]
  rfl

@[simp]
theorem supportIdeal_comap (φ : R →+* S) (β : RealSpectrum S) :
    (comap φ β).supportIdeal = Ideal.comap φ β.supportIdeal :=
  Subsemiring.supportIdeal_comap β.asSubsemiring β.isSpanning φ

@[simp]
theorem support_comap (φ : R →+* S) (β : RealSpectrum S) :
    (comap φ β).support = PrimeSpectrum.comap φ β.support :=
  PrimeSpectrum.ext (supportIdeal_comap φ β)

@[simp]
theorem preimage_comap_zeroLocus (φ : R →+* S) (A : Set R) :
    comap φ ⁻¹' zeroLocus A = zeroLocus (φ '' A) := by
  ext β
  simp only [Set.mem_preimage, mem_zeroLocus_iff, supportIdeal_comap, Set.image_subset_iff]
  rfl

/-- Preimage of a basic Harrison open $\mathcal{U}(s)$ along `RealSpectrum.comap φ` equals
$\mathcal{U}(\varphi(s))$. -/
theorem preimage_comap_basicOpen [DecidableEq S] (φ : R →+* S) (s : Finset R) :
    comap φ ⁻¹' basicOpen s = basicOpen (s.image φ) := by
  ext β
  simp [mem_basicOpen_iff]

/-- `RealSpectrum.comap φ` is continuous in the Harrison topology for any ring homomorphism
$\varphi : R \to+* S$. -/
@[continuity, fun_prop]
theorem continuous_comap (φ : R →+* S) : Continuous (comap φ) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨f, rfl⟩
  rw [preimage_comap_posLocus]
  exact isOpen_posLocus (φ f)

/-- `RealSpectrum.comap φ` is injective whenever $\varphi : R \to+* S$ is surjective. -/
theorem comap_injective_of_surjective (φ : R →+* S) (hφ : Function.Surjective φ) :
    Function.Injective (comap φ) := by
  intro β₁ β₂ h
  ext y
  obtain ⟨x, rfl⟩ := hφ y
  exact ext_iff_mem.mp h x

/-- Order isomorphism on `RealSpectrum` induced by a ring isomorphism $e : R \simeq+* S$. -/
def comapEquiv (e : R ≃+* S) : RealSpectrum R ≃o RealSpectrum S where
  toFun := comap e.symm.toRingHom
  invFun := comap e.toRingHom
  left_inv α := by
    rw [← comap_comp_apply, RingEquiv.symm_toRingHom_comp_toRingHom, comap_id_apply]
  right_inv β := by
    rw [← comap_comp_apply, RingEquiv.toRingHom_comp_symm_toRingHom, comap_id_apply]
  map_rel_iff' :=
    ⟨fun h ↦ by
      simpa [← comap_comp_apply, RingEquiv.symm_toRingHom_comp_toRingHom] using
        comap_monotone e.toRingHom h,
      fun h ↦ comap_monotone e.symm.toRingHom h⟩

@[simp]
theorem comapEquiv_apply (e : R ≃+* S) (α : RealSpectrum R) :
    comapEquiv e α = comap e.symm.toRingHom α := by
  rfl

@[simp]
theorem comapEquiv_symm (e : R ≃+* S) : (comapEquiv e).symm = comapEquiv e.symm := by
  rfl

/-- Homeomorphism between real spectra induced by a ring isomorphism $e : R \simeq+* S$. -/
def homeomorphOfRingEquiv (e : R ≃+* S) : RealSpectrum R ≃ₜ RealSpectrum S where
  toEquiv := (comapEquiv e).toEquiv
  continuous_toFun := continuous_comap e.symm.toRingHom
  continuous_invFun := continuous_comap e.toRingHom

@[simp]
theorem homeomorphOfRingEquiv_apply (e : R ≃+* S) (α : RealSpectrum R) :
    homeomorphOfRingEquiv e α = comap e.symm.toRingHom α := by
  rfl

@[simp]
theorem homeomorphOfRingEquiv_symm (e : R ≃+* S) :
    (homeomorphOfRingEquiv e).symm = homeomorphOfRingEquiv e.symm := by
  rfl

@[simp]
theorem homeomorphOfRingEquiv_refl :
    homeomorphOfRingEquiv (RingEquiv.refl R) = Homeomorph.refl (RealSpectrum R) := by
  rfl

/-- `homeomorphOfRingEquiv` preserves composition of ring isomorphisms. -/
theorem homeomorphOfRingEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (homeomorphOfRingEquiv e₁).trans (homeomorphOfRingEquiv e₂) =
      homeomorphOfRingEquiv (e₁.trans e₂) := by
  rfl

end Comap

section OrderedRingsAndWitnesses

/-- The canonical prime cone $\{a \in R \mid 0 \le a\} \in \mathrm{Sper}(R)$ of a linearly ordered
strictly ordered commutative ring $R$. -/
def ofLinearOrder (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    RealSpectrum R where
  asSubsemiring := Subsemiring.nonneg R
  isOrdering := by
    have hspan : (Subsemiring.nonneg R).IsSpanning :=
      Subsemiring.isSpanning_def.mpr fun a ↦ (le_total 0 a).imp id neg_nonneg.mpr
    have hsupp : (Subsemiring.nonneg R).supportIdeal hspan = ⊥ := by
      ext a
      rw [Subsemiring.mem_supportIdeal, Subsemiring.mem_support, Subsemiring.mem_nonneg,
        Subsemiring.mem_nonneg, neg_nonneg, Ideal.mem_bot]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by simp [h]⟩
    exact Subsemiring.IsOrdering.of_isPrime_supportIdeal hspan (hsupp ▸ Ideal.isPrime_bot)

theorem ofLinearOrder_def (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    (ofLinearOrder R).asSubsemiring = Subsemiring.nonneg R := by
  rfl

@[simp, grind =]
theorem mem_ofLinearOrder_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a : R} : a ∈ ofLinearOrder R ↔ 0 ≤ a :=
  Iff.rfl

theorem ofLinearOrder_mem_posLocus_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a : R} : ofLinearOrder R ∈ posLocus a ↔ 0 < a := by
  simp [mem_posLocus_iff]

@[simp]
theorem supportIdeal_ofLinearOrder (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] : (ofLinearOrder R).supportIdeal = ⊥ := by
  ext a
  simp only [mem_supportIdeal_iff, mem_ofLinearOrder_iff, neg_nonneg, Ideal.mem_bot]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ by simp [h]⟩

/-- The prime cone $\alpha_\varphi = \{a \in R \mid 0 \le \varphi(a)\} \in \mathrm{Sper}(R)$ induced
by a ring homomorphism $\varphi : R \to+* F$ into a strictly ordered commutative ring $F$. -/
def ofRingHom {R F : Type*} [CommRing R] [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (φ : R →+* F) : RealSpectrum R :=
  comap φ (ofLinearOrder F)

theorem ofRingHom_def {R F : Type*} [CommRing R] [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] (φ : R →+* F) : ofRingHom φ = comap φ (ofLinearOrder F) := by
  rfl

@[simp, grind =]
theorem mem_ofRingHom_iff {R F : Type*} [CommRing R] [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {φ : R →+* F} {a : R} : a ∈ ofRingHom φ ↔ 0 ≤ φ a :=
  Iff.rfl

theorem ofRingHom_mem_posLocus_iff {R F : Type*} [CommRing R] [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {φ : R →+* F} {a : R} : ofRingHom φ ∈ posLocus a ↔ 0 < φ a := by
  simp [ofRingHom_def]

@[simp]
theorem supportIdeal_ofRingHom {R F : Type*} [CommRing R] [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] (φ : R →+* F) : (ofRingHom φ).supportIdeal = RingHom.ker φ := by
  rw [ofRingHom_def, supportIdeal_comap, supportIdeal_ofLinearOrder, RingHom.ker_eq_comap_bot]

/-- Witness: $\mathrm{Sper}(\mathbb{Z})$ consists of the unique standard prime cone
`RealSpectrum.ofLinearOrder ℤ`. -/
instance instUniqueInt : Unique (RealSpectrum ℤ) where
  default := ofLinearOrder ℤ
  uniq α := by
    ext n
    rw [mem_ofLinearOrder_iff]
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) :=
        ⟨(-n - 1).toNat, by omega⟩
      have hk_mem : (k : ℤ) ∈ α := by simp
      have hneg1 : (-1 : ℤ) ∈ α := by
        have hsum : (k : ℤ) + n = -1 := by omega
        exact hsum ▸ add_mem hk_mem hn
      exact α.neg_one_notMem hneg1
    · lift n to ℕ using hn
      exact natCast_mem α n

/-- Witness: $\mathrm{Sper}(\mathbb{Q})$ consists of the unique standard prime cone
`RealSpectrum.ofLinearOrder ℚ`. -/
instance instUniqueRat : Unique (RealSpectrum ℚ) where
  default := ofLinearOrder ℚ
  uniq α := by
    ext q
    rw [mem_ofLinearOrder_iff]
    have hint : comap (Int.castRingHom ℚ) α = ofLinearOrder ℤ := Subsingleton.elim _ _
    have hnum_den : (q.num : ℚ) * (q.den : ℚ) ∈ α ↔ 0 ≤ q := by
      have hmem := ext_iff_mem.mp hint (q.num * (q.den : ℤ))
      rw [mem_comap_iff, eq_intCast, Int.cast_mul, Int.cast_natCast, mem_ofLinearOrder_iff] at hmem
      rw [hmem]
      have hden_pos : (0 : ℤ) < q.den := Int.natCast_pos.mpr q.pos
      rw [mul_nonneg_iff_of_pos_right hden_pos, Rat.num_nonneg]
    refine ⟨fun hq ↦ hnum_den.mp ?_, fun hq ↦ ?_⟩
    · have hden2 : ((q.den : ℚ) ^ 2) ∈ α := α.sq_mem q.den
      have hprod : q * ((q.den : ℚ) ^ 2) = (q.num : ℚ) * (q.den : ℚ) := by
        calc q * (q.den : ℚ) ^ 2 = (q * q.den) * q.den := by ring
          _ = (q.num : ℚ) * q.den := by rw [Rat.mul_den_eq_num]
      exact hprod ▸ mul_mem hq hden2
    · have hinv2 : ((q.den : ℚ)⁻¹ ^ 2) ∈ α := α.sq_mem (q.den : ℚ)⁻¹
      have hprod : ((q.num : ℚ) * (q.den : ℚ)) * ((q.den : ℚ)⁻¹ ^ 2) = q := by
        have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        calc ((q.num : ℚ) * q.den) * (q.den : ℚ)⁻¹ ^ 2
            = (q.num : ℚ) / q.den * (q.den * (q.den : ℚ)⁻¹) := by ring
          _ = q := by rw [mul_inv_cancel₀ hne, mul_one, Rat.num_div_den]
      exact hprod ▸ mul_mem (hnum_den.mpr hq) hinv2

/-- Witness: $\mathrm{Sper}(\mathbb{Z}/2\mathbb{Z})$ is empty on the nontrivial ring `ZMod 2`. -/
instance instIsEmptyZModTwo : IsEmpty (RealSpectrum (ZMod 2)) :=
  ⟨fun α ↦ α.neg_one_notMem (by
    have h1 : (-1 : ZMod 2) = 1 := by decide
    rw [h1]
    exact one_mem α)⟩

end OrderedRingsAndWitnesses

end RealSpectrum

end PaperLib
