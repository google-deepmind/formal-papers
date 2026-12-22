module
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Combinatorics.SmallUnitDistance.PlanarObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.IntegralDomain
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.NumberTheory.Chebotarev.Density.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
/-!
# Algebraic $K_{2, t}$-Free Graphs and Füredi's Asymptotic Theorem
Füredi's 1996 construction of dense $K_{2, t}$-free graphs over finite fields and
$\mathrm{ex}(n, K_{2, t}) \sim \frac{1}{2}\sqrt{t - 1}\, n^{3/2}$ (`t ≥ 2`).

## Main declarations (`SimpleGraph`)
`FurediVertex`, `furediFieldGraph`, `IsFurediSpecial`, `AreFurediCollinear`, `card_furediVertex`,
`degree_furediFieldGraph_of_not_special`, `degree_furediFieldGraph_of_special`,
`free_completeBipartiteGraph_two_furediFieldGraph`, `furediPrimePower`, `furediGraph`,
`exists_field_embedding_furediGraph`,
`tendsto_extremalNumber_completeBipartiteGraph_two_div_rpow`,
`extremalNumber_completeBipartiteGraph_two_isEquivalent`.

## Source correspondence (`source/.../FurediGraph.tex`, )
* `FurediNonzeroPair`, `furediSetoid`, `furediSetoid_apply`,
  `FurediVertex`, `instFintypeFurediVertex`, `furediFieldGraph`, `furediFieldGraph_def`,
  `furediFieldGraph_adj_mk`, `IsFurediSpecial`, `isFurediSpecial_def`, `isFurediSpecial_mk_iff`,
  `AreFurediCollinear`, `areFurediCollinear_mk_iff`, `areFurediCollinear_refl`.
* `mul_card_furediVertex`, `card_furediVertex`,
  `degree_furediFieldGraph_of_not_special`, `degree_furediFieldGraph_of_special`,
  `card_isFurediSpecial_le`, `card_areFurediCollinear`,
  `le_two_mul_card_edgeFinset_furediFieldGraph`.
*
  `card_commonNeighbors_furediFieldGraph_eq_zero_of_collinear`,
  `card_commonNeighbors_furediFieldGraph_eq_of_not_collinear`,
  `card_commonNeighbors_furediFieldGraph_le_sub_one_of_adj_special`,
  `card_commonNeighbors_furediFieldGraph_le`, `free_completeBipartiteGraph_two_furediFieldGraph`.
* `free_map_iff_of_forall_exists_adj`,
  `labelledCopyCount_map_of_forall_exists_adj`, `copyCount_map_of_forall_exists_adj`.
* `furediPrimePower`, `furediPrimePower_def`,
  `furediPrimePower_le`, `furediPrimePower_mem_of_isPrimePow`,
  `eventually_isPrimePow_furediPrimePower`, `tendsto_furediPrimePower_div_sqrt`,
  `exists_furediField_embedding`, `furediGraph`, `furediGraph_def`,
  `exists_field_embedding_furediGraph`, `free_completeBipartiteGraph_two_furediGraph`.
*
  `two_mul_card_edgeFinset_le_of_free_completeBipartiteGraph_two`,
  `two_mul_extremalNumber_completeBipartiteGraph_two_le`.
*
  `tendsto_extremalNumber_completeBipartiteGraph_two_div_rpow`,
  `extremalNumber_completeBipartiteGraph_two_isEquivalent`.
* `card_furediVertex_zmod_three_two`,
  `free_completeBipartiteGraph_two_three_furediFieldGraph_zmod_five`,
  `twenty_five_le_card_edgeFinset_furediFieldGraph_zmod_five_two`.

## References
Z. Füredi, *J. Combin. Theory Ser. A* **75** (1996), 141–144; Kővári–Sós–Turán (1954).
* Dániel Gerbner, *Generalized Turán problems for $K_{2,t}$*, arXiv:2107.10610 (2021) (source
  licensed under CC0 1.0).
-/
public section
noncomputable section
open Filter Finset
open scoped Topology Asymptotics
namespace SimpleGraph
/-- The punctured plane `(K × K) \ {(0, 0)}` over `K`. -/
abbrev FurediNonzeroPair (K : Type*) [Zero K] : Type _ := {v : K × K // v ≠ (0, 0)}

/-- Equivalence relation on `FurediNonzeroPair K` identifying `x` and `u • x` (`u ^ s = 1`). -/
def furediSetoid (K : Type*) [Field K] (s : ℕ) : Setoid (FurediNonzeroPair K) where
  r x y := ∃ u : K, u ≠ 0 ∧ u ^ s = 1 ∧ y.val = (u * x.val.1, u * x.val.2)
  iseqv := ⟨fun _ ↦ ⟨1, one_ne_zero, one_pow s, by simp⟩,
    fun ⟨u, hu, hus, hy⟩ ↦ ⟨u⁻¹, inv_ne_zero hu, by rw [inv_pow, hus, inv_one],
      by rw [hy]; ext <;> simp [inv_mul_cancel_left₀ hu]⟩,
    fun ⟨u₁, hu₁, hus₁, hy⟩ ⟨u₂, hu₂, hus₂, hz⟩ ↦ ⟨u₂ * u₁, mul_ne_zero hu₂ hu₁,
      by rw [mul_pow, hus₁, hus₂, mul_one], by rw [hz, hy]; ext <;> simp [mul_assoc]⟩⟩

/-- Vertex set `(K × K \ {0}) / μ_s(K)` of Füredi's algebraic graph over `K`. -/
abbrev FurediVertex (K : Type*) [Field K] (s : ℕ) : Type _ := Quotient (furediSetoid K s)

/-- Finite-type instance on `FurediVertex K s` over a finite field `K`. -/
instance instFintypeFurediVertex (K : Type*) [Field K] [Fintype K] (s : ℕ) :
    Fintype (FurediVertex K s) := by classical exact Quotient.fintype (furediSetoid K s)

/-- Classical decidable equality on `FurediVertex K s`. -/
instance instDecidableEqFurediVertex (K : Type*) [Field K] (s : ℕ) :
    DecidableEq (FurediVertex K s) := Classical.decEq _

private abbrev Pair (K : Type*) [Zero K] := FurediNonzeroPair K
section FieldImplicit
variable {K : Type*} [Field K] {s : ℕ}
@[simp] theorem furediSetoid_apply (x y : FurediNonzeroPair K) :
    furediSetoid K s x y ↔ ∃ u : K, u ≠ 0 ∧ u ^ s = 1 ∧ y.val = (u * x.val.1, u * x.val.2) :=
        Iff.rfl

private abbrev mkQ := Quotient.mk (furediSetoid K s)

private def dotRel (s : ℕ) (x y : Pair K) : Prop :=
  x.val.1 * y.val.1 + x.val.2 * y.val.2 ≠ 0 ∧ (x.val.1 * y.val.1 + x.val.2 * y.val.2) ^ s = 1

private lemma dotRel_comm {x y : Pair K} : dotRel s x y ↔ dotRel s y x := by
  simp [dotRel, mul_comm]

private lemma dotRel_wd_imp {x₁ y₁ x₂ y₂ : Pair K} (hx : furediSetoid K s x₁ x₂)
    (hy : furediSetoid K s y₁ y₂) (h : dotRel s x₁ y₁) : dotRel s x₂ y₂ := by
  rcases hx with ⟨u₁, hu₁, hus₁, hx₂⟩; rcases hy with ⟨u₂, hu₂, hus₂, hy₂⟩
  have hd : x₂.val.1 * y₂.val.1 + x₂.val.2 * y₂.val.2 =
      (u₁ * u₂) * (x₁.val.1 * y₁.val.1 + x₁.val.2 * y₁.val.2) := by rw [hx₂, hy₂]; ring
  exact ⟨hd ▸ mul_ne_zero (mul_ne_zero hu₁ hu₂) h.1, by
    dsimp [dotRel] at h ⊢; rw [hd, mul_pow, mul_pow, hus₁, hus₂, one_mul, one_mul, h.2]⟩

private lemma dotRel_wd (s : ℕ) (x₁ y₁ x₂ y₂ : Pair K) (hx : furediSetoid K s x₁ x₂)
    (hy : furediSetoid K s y₁ y₂) : dotRel s x₁ y₁ = dotRel s x₂ y₂ := propext
  ⟨dotRel_wd_imp hx hy, dotRel_wd_imp ((furediSetoid K s).symm hx) ((furediSetoid K s).symm hy)⟩

private def liftRel (s : ℕ) (u v : FurediVertex K s) : Prop :=
  Quotient.liftOn₂ u v (dotRel s) (dotRel_wd s)

private lemma collinear_wd (s : ℕ) (x₁ y₁ x₂ y₂ : Pair K) (hx : furediSetoid K s x₁ x₂)
    (hy : furediSetoid K s y₁ y₂) :
    (x₁.val.1 * y₁.val.2 - x₁.val.2 * y₁.val.1 = 0) =
        (x₂.val.1 * y₂.val.2 - x₂.val.2 * y₂.val.1 = 0) := by
  rcases hx with ⟨u₁, hu₁, -, hx₂⟩; rcases hy with ⟨u₂, hu₂, -, hy₂⟩
  rw [hx₂, hy₂, show (u₁ * x₁.val.1) * (u₂ * y₁.val.2) - (u₁ * x₁.val.2) * (u₂ * y₁.val.1) =
    (u₁ * u₂) * (x₁.val.1 * y₁.val.2 - x₁.val.2 * y₁.val.1) by ring,
    mul_eq_zero, or_iff_right (mul_ne_zero hu₁ hu₂)]
end FieldImplicit
/-- Füredi's algebraic graph over `K`: `⟦x⟧ ≠ ⟦y⟧` are adjacent iff `(x · y) ∈ μ_s(K)`. -/
def furediFieldGraph (K : Type*) [Field K] (s : ℕ) : SimpleGraph (FurediVertex K s) where
  Adj u v := u ≠ v ∧ liftRel s u v; symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
    induction u using Quotient.inductionOn; induction v using Quotient.inductionOn
    exact dotRel_comm.mp h⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Classical decidability of adjacency in `furediFieldGraph K s`. -/
instance instDecidableRelFurediFieldGraphAdj (K : Type*) [Field K] (s : ℕ) :
    DecidableRel (furediFieldGraph K s).Adj := Classical.decRel _

/-- Characterization of `SimpleGraph.furediFieldGraph` via `SimpleGraph.fromRel`. -/
theorem furediFieldGraph_def (K : Type*) [Field K] (s : ℕ) :
    furediFieldGraph K s = SimpleGraph.fromRel (fun u v : FurediVertex K s ↦
      ∃ x y : FurediNonzeroPair K, Quotient.mk (furediSetoid K s) x = u ∧
        Quotient.mk (furediSetoid K s) y = v ∧
        x.val.1 * y.val.1 + x.val.2 * y.val.2 ≠ 0 ∧
            (x.val.1 * y.val.1 + x.val.2 * y.val.2) ^ s = 1) := by
  ext u v; induction u using Quotient.inductionOn with | h x =>
  induction v using Quotient.inductionOn with | h y =>
  change (_ ≠ _ ∧ dotRel s x y) ↔ _; rw [fromRel_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Or.inl ⟨x, y, rfl, rfl, h⟩, fun h ↦ h.elim
    (fun ⟨_, _, hx, hy, h⟩ ↦ dotRel_wd_imp (Quotient.exact hx) (Quotient.exact hy) h)
    fun ⟨_, _, hy, hx, h⟩ ↦
      dotRel_comm.mp (dotRel_wd_imp (Quotient.exact hy) (Quotient.exact hx) h)⟩
section QuotientPredicates
variable {K : Type*} [Field K] {s : ℕ}
@[simp] theorem furediFieldGraph_adj_mk (x y : FurediNonzeroPair K) :
    (furediFieldGraph K s).Adj (Quotient.mk (furediSetoid K s) x)
      (Quotient.mk (furediSetoid K s) y) ↔
      Quotient.mk (furediSetoid K s) x ≠ Quotient.mk (furediSetoid K s) y ∧
        x.val.1 * y.val.1 + x.val.2 * y.val.2 ≠ 0 ∧
            (x.val.1 * y.val.1 + x.val.2 * y.val.2) ^ s = 1 := Iff.rfl

/-- A vertex `v = ⟦(a, b)⟧` is *special* if `a ^ 2 + b ^ 2 ≠ 0` and `(a ^ 2 + b ^ 2) ^ s = 1`. -/
def IsFurediSpecial (v : FurediVertex K s) : Prop := liftRel s v v

@[simp] theorem isFurediSpecial_mk_iff (x : FurediNonzeroPair K) :
    IsFurediSpecial (Quotient.mk (furediSetoid K s) x) ↔
      x.val.1 * x.val.1 + x.val.2 * x.val.2 ≠ 0 ∧
          (x.val.1 * x.val.1 + x.val.2 * x.val.2) ^ s = 1 := Iff.rfl

/-- Representative characterization of `SimpleGraph.IsFurediSpecial`. -/
theorem isFurediSpecial_def (v : FurediVertex K s) : IsFurediSpecial v ↔
    ∃ x : FurediNonzeroPair K, Quotient.mk (furediSetoid K s) x = v ∧
      x.val.1 * x.val.1 + x.val.2 * x.val.2 ≠ 0 ∧
          (x.val.1 * x.val.1 + x.val.2 * x.val.2) ^ s = 1 := by
  induction v using Quotient.inductionOn with | h x => exact ⟨fun h ↦ ⟨x, rfl, h⟩,
    fun ⟨_, hx, h⟩ ↦ dotRel_wd_imp (Quotient.exact hx) (Quotient.exact hx) h⟩

/-- Two vertices `⟦x⟧, ⟦y⟧ ∈ FurediVertex K s` are *collinear* if `x.1 * y.2 - x.2 * y.1 = 0`. -/
def AreFurediCollinear (u v : FurediVertex K s) : Prop :=
  Quotient.liftOn₂ u v (fun x y ↦ x.val.1 * y.val.2 - x.val.2 * y.val.1 = 0) (collinear_wd s)

@[simp] theorem areFurediCollinear_mk_iff (x y : FurediNonzeroPair K) :
    AreFurediCollinear (Quotient.mk (furediSetoid K s) x) (Quotient.mk (furediSetoid K s) y) ↔
      x.val.1 * y.val.2 - x.val.2 * y.val.1 = 0 := Iff.rfl

/-- Every vertex in `FurediVertex K s` is collinear with itself. -/
@[simp] theorem areFurediCollinear_refl (u : FurediVertex K s) : AreFurediCollinear u u := by
  induction u using Quotient.inductionOn; simp [mul_comm]
end QuotientPredicates
private abbrev fG := furediFieldGraph

private abbrev K2t (t : ℕ) := completeBipartiteGraph (Fin 2) (Fin t)

private lemma smul_pair_ne {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (x : Pair K) :
    (u * x.val.1, u * x.val.2) ≠ (0, 0) := fun h ↦ x.property <| by simp_all [Prod.ext_iff]

private lemma smul_pair_inj {K : Type*} [Field K] (x : Pair K) {u₁ u₂ : K}
    (h : (u₁ * x.val.1, u₁ * x.val.2) = (u₂ * x.val.1, u₂ * x.val.2)) : u₁ = u₂ := by
  rcases Prod.mk.inj h with ⟨h1, h2⟩; by_cases hx : x.val.1 = 0
  · exact mul_right_cancel₀ (fun h0 ↦ x.property (Prod.ext hx h0)) h2
  · exact mul_right_cancel₀ hx h1

private lemma unit_of_det_zero {K : Type*} [Field K] {x y : Pair K}
    (hdet : x.val.1 * y.val.2 - x.val.2 * y.val.1 = 0) :
    ∃ t : Kˣ, y.val = (t.val * x.val.1, t.val * x.val.2) := by
  by_cases ha : x.val.1 ≠ 0
  · have hy2 : y.val.2 = (y.val.1 / x.val.1) * x.val.2 := by
      rw [div_mul_eq_mul_div, eq_div_iff ha]; linear_combination hdet
    exact ⟨Units.mk0 _ fun h0 ↦ y.property (Prod.ext (by simp_all) (by simp_all)),
      Prod.ext (div_mul_cancel₀ _ ha).symm hy2⟩
  · push Not at ha; have hb : x.val.2 ≠ 0 := fun hb ↦ x.property (Prod.ext ha hb)
    have hy1 : y.val.1 = 0 := by simpa [ha, hb] using hdet
    exact ⟨Units.mk0 (y.val.2 / x.val.2) (div_ne_zero (fun hy2 ↦ y.property (Prod.ext hy1 hy2)) hb),
      Prod.ext (by simp [hy1, ha]) (div_mul_cancel₀ _ hb).symm⟩

private lemma cramer_iff {K : Type*} [Field K] {a₁ b₁ a₂ b₂ : K} (c d α β : K)
    (hΔ : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    a₁ * c + b₁ * d = α ∧ a₂ * c + b₂ * d = β ↔ c = (b₂ * α - b₁ * β) / (a₁ * b₂ - b₁ * a₂) ∧
      d = (a₁ * β - a₂ * α) / (a₁ * b₂ - b₁ * a₂) := by
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨(eq_div_iff hΔ).mpr (by linear_combination b₂ * h1 - b₁ * h2),
      (eq_div_iff hΔ).mpr (by linear_combination a₁ * h2 - a₂ * h1)⟩
  · subst h1 h2; constructor <;> {
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ]; ring }

private def roots (K : Type*) [Field K] [Fintype K] (s : ℕ) : Finset K :=
  @filter K (fun u ↦ u ≠ 0 ∧ u ^ s = 1) (Classical.decPred _) univ
section RootsAndOrbits
variable {K : Type*} [Field K] [Fintype K] {s : ℕ}
private lemma mem_roots {u : K} : u ∈ roots K s ↔ u ≠ 0 ∧ u ^ s = 1 := by classical simp [roots]

private lemma card_roots_pos : 0 < #(roots K s) :=
  card_pos.mpr ⟨1, mem_roots.mpr ⟨one_ne_zero, one_pow s⟩⟩

private lemma card_roots_units [DecidableEq K] :
    #(roots K s) = #(univ.filter fun u : Kˣ ↦ u ^ s = 1) :=
  card_bij (fun u hu ↦ Units.mk0 u (mem_roots.mp hu).1)
    (fun _ hu ↦ by simp [Units.ext_iff, (mem_roots.mp hu).2])
    (fun _ _ _ _ h ↦ by simpa using congrArg Units.val h) fun u hu ↦
      ⟨u.val, mem_roots.mpr ⟨u.ne_zero, congrArg Units.val (mem_filter.mp hu).2⟩, Units.ext rfl⟩

private lemma card_roots_le (hs : 1 ≤ s) : #(roots K s) ≤ s := by
  classical rw [card_roots_units]; exact IsCyclic.card_pow_eq_one_le (by omega)

private lemma one_le_of_dvd (hdvd : s ∣ Fintype.card K - 1) : 1 ≤ s := Nat.pos_of_ne_zero <|
  ne_zero_of_dvd_ne_zero (by have := Fintype.one_lt_card (α := K); omega) hdvd

private lemma card_roots_eq (hdvd : s ∣ Fintype.card K - 1) : #(roots K s) = s := by
  classical
  have hs := one_le_of_dvd hdvd
  have hdvd_u : s ∣ Fintype.card Kˣ := by rwa [Fintype.card_units]
  rw [card_roots_units, ← sum_card_orderOf_eq_card_pow_eq_one (by omega : s ≠ 0)]
  exact (sum_congr rfl fun _ hm ↦ IsCyclic.card_orderOf_eq_totient
    ((Nat.dvd_of_mem_divisors hm).trans hdvd_u)).trans (Nat.sum_totient s)

private lemma card_raw_eq [DecidableEq K] (P : FurediVertex K s → Prop) [instP : DecidablePred P]
    [instR : DecidablePred fun x : Pair K ↦ P (mkQ (s := s) x)] :
    #(univ.filter fun x : Pair K ↦ P (mkQ (s := s) x)) = #(roots K s) * #(univ.filter P) := by
  rw [Subsingleton.elim instP (Classical.decPred _),
    Subsingleton.elim instR (Classical.decPred _)]; clear instP instR; classical
  have hfib (v : FurediVertex K s) (hv : P v) :
      #((univ.filter fun x : Pair K ↦ P (mkQ (s := s) x)).filter fun a ↦ mkQ (s := s) a = v) =
        #(roots K s) := by
    induction v using Quotient.inductionOn with | h x₀ =>
    symm; refine card_bij (fun u _ ↦ ⟨(u * x₀.val.1, u * x₀.val.2),
        smul_pair_ne (mem_roots.mp ‹_›).1 x₀⟩) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ smul_pair_inj x₀ (congrArg Subtype.val h)) fun y hy ↦ by
        rcases (furediSetoid_apply x₀ y).mp (Quotient.exact (mem_filter.mp hy).2.symm) with
          ⟨u, hu0, hus, hy1⟩
        exact ⟨u, mem_roots.mpr ⟨hu0, hus⟩, Subtype.ext hy1.symm⟩
    · rcases mem_roots.mp hu with ⟨hu0, hus⟩
      have heq : mkQ (s := s) ⟨(u * x₀.val.1, u * x₀.val.2), smul_pair_ne hu0 x₀⟩ = mkQ x₀ :=
        (Quotient.sound ((furediSetoid_apply _ _).mpr ⟨u, hu0, hus, rfl⟩)).symm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by convert hv using 1⟩, heq⟩
  rw [card_eq_sum_card_fiberwise (t := univ.filter P) (f := mkQ)
      fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩,
    sum_congr rfl fun v hv ↦ hfib v (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]

private lemma card_line [DecidableEq K] (x : Pair K) {α : K} (hα : α ≠ 0) :
    #(univ.filter fun y : Pair K ↦ x.val.1 * y.val.1 + x.val.2 * y.val.2 = α) = Fintype.card K := by
  rw [← card_univ (α := K)]; by_cases ha : x.val.1 ≠ 0
  · refine card_bij (fun y _ ↦ y.val.2) (fun _ _ ↦ mem_univ _) (fun _ hy₁ _ hy₂ h ↦ Subtype.ext <|
      Prod.ext (mul_left_cancel₀ ha <| by
        have h1 := (mem_filter.mp hy₁).2; have h2 := (mem_filter.mp hy₂).2
        rw [h] at h1; linear_combination h1 - h2) h) fun d _ ↦
      ⟨⟨((α - x.val.2 * d) / x.val.1, d), fun h0 ↦ hα <| by
        rcases Prod.mk.inj h0 with ⟨h1, rfl⟩
        rw [mul_zero, sub_zero, div_eq_zero_iff] at h1; exact h1.resolve_right ha⟩,
        mem_filter.mpr ⟨mem_univ _, by dsimp; field_simp [ha]; ring⟩, rfl⟩
  · push Not at ha; have hb : x.val.2 ≠ 0 := fun hb ↦ x.property (Prod.ext ha hb)
    refine card_bij (fun y _ ↦ y.val.1) (fun _ _ ↦ mem_univ _) (fun _ hy₁ _ hy₂ h ↦ Subtype.ext <|
      Prod.ext h (mul_left_cancel₀ hb <| by
        have h1 := (mem_filter.mp hy₁).2; have h2 := (mem_filter.mp hy₂).2
        rw [ha, zero_mul, zero_add] at h1 h2; exact h1.trans h2.symm)) fun c _ ↦
      ⟨⟨(c, α / x.val.2), fun h0 ↦ by simp_all⟩,
        mem_filter.mpr ⟨mem_univ _, by simp [ha, mul_div_cancel₀ α hb]⟩, rfl⟩

private lemma card_liftRel (v : FurediVertex K s) [inst : DecidablePred (liftRel s v)] :
    #(univ.filter (liftRel s v)) = Fintype.card K := by
  rw [Subsingleton.elim inst (Classical.decPred _)]; classical
  induction v using Quotient.inductionOn with | h x =>
  let S := univ.filter fun y : Pair K ↦ dotRel s x y
  have hraw : #S = #(roots K s) * Fintype.card K := by
    rw [card_eq_sum_card_fiberwise (s := S) (t := roots K s)
      (f := fun y : Pair K ↦ x.val.1 * y.val.1 + x.val.2 * y.val.2) fun _ hy ↦
        mem_roots.mpr (mem_filter.mp hy).2, sum_congr rfl fun α hα ↦ by
        rcases mem_roots.mp hα with ⟨hα0, hαs⟩
        rw [show (S.filter fun y ↦ x.val.1 * y.val.1 + x.val.2 * y.val.2 = α) =
            univ.filter fun y ↦ x.val.1 * y.val.1 + x.val.2 * y.val.2 = α by
          dsimp [S]; rw [filter_filter]; exact filter_congr fun _ _ ↦
            ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.symm ▸ hα0, h.symm ▸ hαs⟩, h⟩⟩, card_line x hα0],
      sum_const, smul_eq_mul]
  exact Nat.eq_of_mul_eq_mul_left card_roots_pos
    ((card_raw_eq (liftRel s (mkQ x))).symm.trans hraw)

private lemma card_sq_le [DecidableEq K] (c : K) : #(univ.filter fun b : K ↦ b * b = c) ≤ 2 := by
  let P : Polynomial K := Polynomial.X ^ 2 - Polynomial.C c
  have hdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := c)
  have hne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  refine (card_le_card (t := P.roots.toFinset) fun b hb ↦ ?_).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg.le))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  simp [P, sq, (mem_filter.mp hb).2]

private lemma card_bothLiftRel {u v : FurediVertex K s} (hncol : ¬AreFurediCollinear u v)
    [inst : DecidablePred fun w ↦ liftRel s u w ∧ liftRel s v w] :
    #(univ.filter fun w ↦ liftRel s u w ∧ liftRel s v w) = #(roots K s) := by
  rw [Subsingleton.elim inst (Classical.decPred _)]; classical
  induction u using Quotient.inductionOn with | h x₁ =>
  induction v using Quotient.inductionOn with | h x₂ =>
  have hΔ : x₁.val.1 * x₂.val.2 - x₁.val.2 * x₂.val.1 ≠ 0 := hncol
  have hraw : #(univ.filter fun z : Pair K ↦ dotRel s x₁ z ∧ dotRel s x₂ z) =
      #(roots K s) * #(roots K s) := by
    rw [← card_product]; refine card_bij
      (fun z _ ↦ (x₁.val.1 * z.val.1 + x₁.val.2 * z.val.2, x₂.val.1 * z.val.1 + x₂.val.2 * z.val.2))
      (fun _ hz ↦ mem_product.mpr ⟨mem_roots.mpr (mem_filter.mp hz).2.1,
        mem_roots.mpr (mem_filter.mp hz).2.2⟩) (fun z₁ _ z₂ _ h ↦ Subtype.ext <| Prod.ext
        (((cramer_iff z₁.val.1 z₁.val.2 _ _ hΔ).mp (Prod.mk.inj h)).1.trans
          ((cramer_iff z₂.val.1 z₂.val.2 _ _ hΔ).mp ⟨rfl, rfl⟩).1.symm)
        (((cramer_iff z₁.val.1 z₁.val.2 _ _ hΔ).mp (Prod.mk.inj h)).2.trans
          ((cramer_iff z₂.val.1 z₂.val.2 _ _ hΔ).mp ⟨rfl, rfl⟩).2.symm))
      fun ⟨α, β⟩ hαβ ↦ by
        rcases mem_product.mp hαβ with ⟨hα, hβ⟩
        rcases (cramer_iff ((x₂.val.2 * α - x₁.val.2 * β) / (x₁.val.1 * x₂.val.2 -
            x₁.val.2 * x₂.val.1))
          ((x₁.val.1 * β - x₂.val.1 * α) / (x₁.val.1 * x₂.val.2 - x₁.val.2 * x₂.val.1)) α β hΔ).mpr
          ⟨rfl, rfl⟩ with ⟨h1, h2⟩
        exact ⟨⟨(_, _), fun h0 ↦ (mem_roots.mp hα).1 <| by simp_all⟩, mem_filter.mpr ⟨mem_univ _,
          ⟨h1.symm ▸ (mem_roots.mp hα).1, h1.symm ▸ (mem_roots.mp hα).2⟩,
          ⟨h2.symm ▸ (mem_roots.mp hβ).1, h2.symm ▸ (mem_roots.mp hβ).2⟩⟩, Prod.ext h1 h2⟩
  convert Nat.eq_of_mul_eq_mul_left card_roots_pos
    ((card_raw_eq (fun w ↦ liftRel s (mkQ x₁) w ∧ liftRel s (mkQ x₂) w)).symm.trans hraw)

private lemma cn_eq_erase [DecidableEq (FurediVertex K s)] [DecidableRel (fG K s).Adj]
    (u v : FurediVertex K s) [DecidablePred fun w ↦ liftRel s u w ∧ liftRel s v w] :
    (fG K s).neighborFinset u ∩ (fG K s).neighborFinset v =
      ((univ.filter fun w ↦ liftRel s u w ∧ liftRel s v w).erase u).erase v := by
  ext w; simp only [mem_inter, mem_neighborFinset, mem_erase, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨hu, hv⟩ ↦ ⟨hv.1.symm, hu.1.symm, hu.2, hv.2⟩,
    fun ⟨hwv, hwu, hlu, hlv⟩ ↦ ⟨⟨hwu.symm, hlu⟩, ⟨hwv.symm, hlv⟩⟩⟩
end RootsAndOrbits
/-- Exact orbit-counting equation `s * |FurediVertex K s| = |K|^2 - 1` when `s ∣ |K| - 1`. -/
theorem mul_card_furediVertex (K : Type*) [Field K] [Fintype K] {s : ℕ}
    (hdvd : s ∣ Fintype.card K - 1) :
    s * Fintype.card (FurediVertex K s) = Fintype.card K ^ 2 - 1 := by
  classical
  have horb := card_raw_eq (K := K) (s := s) (fun _ ↦ True)
  simp only [filter_true_of_mem, implies_true, card_univ, card_roots_eq hdvd] at horb
  rw [← horb, Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_subtype_eq (0, 0), sq]

/-- Exact vertex count `|FurediVertex K s| = (|K|^2 - 1) / s` when `s ∣ |K| - 1`. -/
theorem card_furediVertex (K : Type*) [Field K] [Fintype K] {s : ℕ}
    (hdvd : s ∣ Fintype.card K - 1) :
    Fintype.card (FurediVertex K s) = (Fintype.card K ^ 2 - 1) / s := by
  rw [← mul_card_furediVertex K hdvd, Nat.mul_div_cancel_left _ (one_le_of_dvd hdvd)]
section Degrees
variable {K : Type*} [Field K] [Fintype K] {s : ℕ} [DecidableRel (furediFieldGraph K s).Adj]
/-- Every non-special vertex of `furediFieldGraph K s` has exact degree `Fintype.card K`. -/
theorem degree_furediFieldGraph_of_not_special {v : FurediVertex K s} (hv : ¬IsFurediSpecial v) :
    (furediFieldGraph K s).degree v = Fintype.card K := by
  classical rw [← card_neighborFinset_eq_degree, show (fG K s).neighborFinset v =
      univ.filter (liftRel s v) by
    ext w; simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hvw ↦ hv (hvw ▸ h), h⟩⟩, card_liftRel]

/-- Every special vertex of `furediFieldGraph K s` has exact degree `Fintype.card K - 1`. -/
theorem degree_furediFieldGraph_of_special {v : FurediVertex K s} (hv : IsFurediSpecial v) :
    (furediFieldGraph K s).degree v = Fintype.card K - 1 := by
  classical rw [← card_neighborFinset_eq_degree, show (fG K s).neighborFinset v =
      (univ.filter (liftRel s v)).erase v by
    ext w; simp only [mem_neighborFinset, mem_erase, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hne, hl⟩ ↦ ⟨hne.symm, hl⟩, fun ⟨hne, hl⟩ ↦ ⟨hne.symm, hl⟩⟩,
    card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, show liftRel s v v from hv⟩), card_liftRel]
end Degrees
/-- At most `2 * Fintype.card K` vertices of `FurediVertex K s` satisfy `IsFurediSpecial`. -/
theorem card_isFurediSpecial_le (K : Type*) [Field K] [Fintype K] (s : ℕ)
    [inst : DecidablePred (IsFurediSpecial (K := K) (s := s))] :
    #(univ.filter (IsFurediSpecial (K := K) (s := s))) ≤ 2 * Fintype.card K := by
  rw [Subsingleton.elim inst (Classical.decPred _)]; clear inst; classical
  let U := (roots K s ×ˢ (univ : Finset K)).biUnion fun p ↦
    (univ.filter fun b : K ↦ b * b = p.1 - p.2 * p.2).image (p.2, ·)
  have hinj : #(univ.filter fun x : Pair K ↦ IsFurediSpecial (mkQ (s := s) x)) ≤ #U :=
    card_le_card_of_injOn Subtype.val (fun x hx ↦ mem_biUnion.mpr
      ⟨(x.val.1 * x.val.1 + x.val.2 * x.val.2, x.val.1),
        mem_product.mpr ⟨mem_roots.mpr (mem_filter.mp hx).2, mem_univ _⟩,
        mem_image.mpr ⟨x.val.2, mem_filter.mpr ⟨mem_univ _, by ring⟩, Prod.eta x.val⟩⟩)
      fun _ _ _ _ h ↦ Subtype.ext h
  have hU : #U ≤ #(roots K s) * (2 * Fintype.card K) :=
    card_biUnion_le.trans <| (sum_le_sum fun _ _ ↦ card_image_le.trans (card_sq_le _)).trans <| by
      rw [sum_const, card_product, card_univ, smul_eq_mul]; ring_nf; rfl
  exact Nat.le_of_mul_le_mul_left (card_raw_eq (IsFurediSpecial (K := K) (s := s)) ▸
    hinj.trans hU) card_roots_pos

/-- When `s ∣ |K| - 1`, exactly `(|K| - 1) / s` vertices are collinear with `u`. -/
theorem card_areFurediCollinear (K : Type*) [Field K] [Fintype K] {s : ℕ}
    (hdvd : s ∣ Fintype.card K - 1) (u : FurediVertex K s)
    [inst : DecidablePred (AreFurediCollinear u)] :
    #(univ.filter (AreFurediCollinear u)) = (Fintype.card K - 1) / s := by
  rw [Subsingleton.elim inst (Classical.decPred _)]; classical
  induction u using Quotient.inductionOn with | h x =>
  have horb := card_raw_eq (AreFurediCollinear (mkQ (s := s) x))
  have hraw : #(univ.filter fun y : Pair K ↦ x.val.1 * y.val.2 - x.val.2 * y.val.1 = 0) =
      Fintype.card K - 1 := by
    rw [← Fintype.card_units]; symm; refine card_bij
      (fun t : Kˣ ↦ fun _ ↦ ⟨(t.val * x.val.1, t.val * x.val.2), smul_pair_ne t.ne_zero x⟩)
      (fun _ _ ↦ by simp only [mem_filter, mem_univ, true_and]; ring)
      (fun _ _ _ _ h ↦ Units.ext (smul_pair_inj x (congrArg Subtype.val h))) fun y hy ↦
        let ⟨t, ht⟩ := unit_of_det_zero (mem_filter.mp hy).2; ⟨t, mem_univ _, Subtype.ext ht.symm⟩
  rw [card_roots_eq hdvd] at horb
  rw [← horb.symm.trans hraw, Nat.mul_div_cancel_left _ (one_le_of_dvd hdvd)]

/-- Edge lower bound `(|FurediVertex K s| - 2) * |K| ≤ 2 * #(furediFieldGraph K s).edgeFinset`. -/
theorem le_two_mul_card_edgeFinset_furediFieldGraph (K : Type*) [Field K] [Fintype K] (s : ℕ)
    [inst : DecidableRel (furediFieldGraph K s).Adj] :
    (Fintype.card (FurediVertex K s) - 2) * Fintype.card K ≤
      2 * #(furediFieldGraph K s).edgeFinset := by
  rw [Subsingleton.elim inst (Classical.decRel _)]; clear inst; classical
  have hid : 2 * #(furediFieldGraph K s).edgeFinset +
      #(univ.filter (IsFurediSpecial (K := K) (s := s))) =
      Fintype.card (FurediVertex K s) * Fintype.card K := by
    rw [← (furediFieldGraph K s).sum_degrees_eq_twice_card_edges, card_filter, ← sum_add_distrib]
    have hterm (v : FurediVertex K s) : (furediFieldGraph K s).degree v +
        (if IsFurediSpecial v then 1 else 0) = Fintype.card K := by
      have := Fintype.one_lt_card (α := K); by_cases hv : IsFurediSpecial v
      · simp only [hv, ↓reduceIte, degree_furediFieldGraph_of_special hv]; omega
      · simp only [hv, ↓reduceIte, degree_furediFieldGraph_of_not_special hv, add_zero]
    simp [hterm]
  have hspec := card_isFurediSpecial_le K s; rw [Nat.sub_mul]; omega
section Codegrees
variable {K : Type*} [Field K] [Fintype K] {s : ℕ} [DecidableEq (FurediVertex K s)]
  [DecidableRel (furediFieldGraph K s).Adj]
/-- Distinct collinear vertices in `furediFieldGraph K s` have zero common neighbors. -/
theorem card_commonNeighbors_furediFieldGraph_eq_zero_of_collinear {u v : FurediVertex K s}
    (huv : u ≠ v) (hcol : AreFurediCollinear u v) :
    #((furediFieldGraph K s).neighborFinset u ∩ (furediFieldGraph K s).neighborFinset v) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
  rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
  induction u using Quotient.inductionOn with | h x₁ =>
  induction v using Quotient.inductionOn with | h x₂ =>
  induction w using Quotient.inductionOn with | h z =>
  obtain ⟨t, ht⟩ := unit_of_det_zero (areFurediCollinear_mk_iff x₁ x₂ |>.mp hcol)
  rw [furediFieldGraph_adj_mk, furediFieldGraph_adj_mk] at hw
  have hdot : x₂.val.1 * z.val.1 + x₂.val.2 * z.val.2 =
      t.val * (x₁.val.1 * z.val.1 + x₁.val.2 * z.val.2) := by rw [ht]; ring
  have hp := congrArg (· ^ s) hdot; rw [mul_pow, hw.1.2.2, hw.2.2.2, mul_one] at hp
  exact huv (Quotient.sound ⟨t.val, t.ne_zero, hp.symm, ht⟩)

/-- Non-collinear vertices not forming an edge with a special endpoint have exact codegree `s`. -/
theorem card_commonNeighbors_furediFieldGraph_eq_of_not_collinear (hdvd : s ∣ Fintype.card K - 1)
    {u v : FurediVertex K s} (hncol : ¬AreFurediCollinear u v)
    (hnspec : ¬((furediFieldGraph K s).Adj u v ∧ (IsFurediSpecial u ∨ IsFurediSpecial v))) :
    #((furediFieldGraph K s).neighborFinset u ∩ (furediFieldGraph K s).neighborFinset v) = s := by
  classical
  have huv : u ≠ v := fun h ↦ hncol (h ▸ areFurediCollinear_refl u)
  let S := univ.filter fun w ↦ liftRel s u w ∧ liftRel s v w
  have hu_not : u ∉ S := fun hu ↦ hnspec
    ⟨((fG K s).adj_comm v u).mp ⟨huv.symm, (mem_filter.mp hu).2.2⟩, Or.inl (mem_filter.mp hu).2.1⟩
  have hv_not : v ∉ S.erase u := fun hv ↦ by
    rcases (mem_filter.mp (mem_of_mem_erase hv)).2 with ⟨huv', hvv⟩
    exact hnspec ⟨⟨huv, huv'⟩, Or.inr hvv⟩
  rw [cn_eq_erase u v, erase_eq_of_notMem hv_not, erase_eq_of_notMem hu_not,
    card_bothLiftRel hncol, card_roots_eq hdvd]

/-- Adjacent vertices with at least one special endpoint have codegree `≤ s - 1` (`1 ≤ s`). -/
theorem card_commonNeighbors_furediFieldGraph_le_sub_one_of_adj_special (hs : 1 ≤ s)
    {u v : FurediVertex K s} (hadj : (furediFieldGraph K s).Adj u v)
    (hspec : IsFurediSpecial u ∨ IsFurediSpecial v) :
    #((furediFieldGraph K s).neighborFinset u ∩ (furediFieldGraph K s).neighborFinset v) ≤
      s - 1 := by
  classical
  by_cases hcol : AreFurediCollinear u v
  · simp [card_commonNeighbors_furediFieldGraph_eq_zero_of_collinear hadj.ne hcol]
  · have hSle := (card_bothLiftRel hcol).trans_le (card_roots_le hs)
    rw [cn_eq_erase u v]; rcases hspec with hu | hv
    · exact card_erase_le.trans ((card_erase_of_mem
        (mem_filter.mpr ⟨mem_univ _, hu, hadj.symm.2⟩)).trans_le (Nat.sub_le_sub_right hSle 1))
    · exact (card_erase_of_mem (mem_erase.mpr ⟨hadj.ne.symm,
        mem_filter.mpr ⟨mem_univ _, hadj.2, hv⟩⟩)).trans_le
        ((Nat.sub_le_sub_right card_erase_le 1).trans (Nat.sub_le_sub_right hSle 1))

/-- Every pair of distinct vertices in `furediFieldGraph K s` (`1 ≤ s`) has codegree `≤ s`. -/
theorem card_commonNeighbors_furediFieldGraph_le (hs : 1 ≤ s) {u v : FurediVertex K s}
    (huv : u ≠ v) :
    #((furediFieldGraph K s).neighborFinset u ∩ (furediFieldGraph K s).neighborFinset v) ≤ s := by
  classical
  by_cases hcol : AreFurediCollinear u v
  · rw [card_commonNeighbors_furediFieldGraph_eq_zero_of_collinear huv hcol]; exact Nat.zero_le _
  · rw [cn_eq_erase u v]; exact (card_erase_le.trans card_erase_le).trans
      ((card_bothLiftRel hcol).trans_le (card_roots_le hs))
end Codegrees
/-- Füredi's algebraic graph `furediFieldGraph K (t - 1)` is $K_{2, t}$-free for all `t ≥ 2`. -/
theorem free_completeBipartiteGraph_two_furediFieldGraph (K : Type*) [Field K] [Finite K] {t : ℕ}
    (ht : 2 ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free (furediFieldGraph K (t - 1)) := by
  let _ : Fintype K := Fintype.ofFinite K; classical
  rw [completeBipartiteGraph_two_free_iff (by omega : 1 ≤ t)]
  exact fun _ _ huv ↦ card_commonNeighbors_furediFieldGraph_le (by omega : 1 ≤ t - 1) huv
open Real
private def mapHom {V₀ V₁ : Type*} (G₀ : SimpleGraph V₀) (f : V₀ ↪ V₁) : G₀ →g G₀.map f :=
  ⟨f, fun hab ↦ ⟨f.injective.ne hab.ne, _, _, hab, rfl, rfl⟩⟩

@[simp] private lemma coe_mapHom {V₀ V₁ : Type*} (G₀ : SimpleGraph V₀) (f : V₀ ↪ V₁) :
    ⇑(mapHom G₀ f) = f := rfl

private lemma copyPre {W V₀ V₁ : Type*} {H : SimpleGraph W} (hH : ∀ w : W, ∃ w', H.Adj w w')
    {G₀ : SimpleGraph V₀} {f : V₀ ↪ V₁} (c' : Copy H (G₀.map f)) (w : W) :
    ∃ a : V₀, f a = c' w := by
  obtain ⟨w', hww'⟩ := hH w; obtain ⟨_, a, _, _, ha, _⟩ := c'.toHom.map_adj hww'; exact ⟨a, ha⟩

private def copyEquiv {W V₀ V₁ : Type*} {H : SimpleGraph W} (hH : ∀ w : W, ∃ w', H.Adj w w')
    (G₀ : SimpleGraph V₀) (f : V₀ ↪ V₁) : Copy H G₀ ≃ Copy H (G₀.map f) where
  toFun c := ⟨(mapHom G₀ f).comp c.toHom, f.injective.comp c.injective⟩
  invFun c' := let pre := copyPre hH c'
    { toHom := ⟨fun w ↦ (pre w).choose, fun hadj ↦ by
        obtain ⟨_, a, b, hab, ha, hb⟩ := c'.toHom.map_adj hadj
        rwa [f.injective (ha.trans (pre _).choose_spec.symm),
          f.injective (hb.trans (pre _).choose_spec.symm)] at hab⟩
      injective' w₁ w₂ h := c'.injective <| by
        change c' w₁ = c' w₂
        rw [← (pre w₁).choose_spec, ← (pre w₂).choose_spec]; exact congrArg f h }
  left_inv _ := by ext w; exact f.injective (copyPre hH _ w).choose_spec
  right_inv c' := by ext w; exact (copyPre hH c' w).choose_spec

/-- Pushing `G₀` forward along `f` preserves `H`-freeness when `H` has no isolated vertices. -/
theorem free_map_iff_of_forall_exists_adj {W V₀ V₁ : Type*} {H : SimpleGraph W}
    (hH : ∀ w : W, ∃ w', H.Adj w w') (G₀ : SimpleGraph V₀) (f : V₀ ↪ V₁) :
    H.Free (G₀.map f) ↔ H.Free G₀ := (copyEquiv hH G₀ f).symm.nonempty_congr.not

/-- Pushing `G₀` along `f` preserves `labelledCopyCount H` when `H` has no isolated vertices. -/
theorem labelledCopyCount_map_of_forall_exists_adj {W V₀ V₁ : Type*} [Fintype W] [Fintype V₀]
    [Fintype V₁] {H : SimpleGraph W} (hH : ∀ w : W, ∃ w', H.Adj w w') (G₀ : SimpleGraph V₀)
    (f : V₀ ↪ V₁) : (G₀.map f).labelledCopyCount H = G₀.labelledCopyCount H := by
  classical rw [labelledCopyCount, labelledCopyCount]
  convert Fintype.card_congr (copyEquiv hH G₀ f).symm

/-- Pushing `G₀` forward along `f` preserves `copyCount H` when `H` has no isolated vertices. -/
theorem copyCount_map_of_forall_exists_adj {W V₀ V₁ : Type*} [Finite W] [Fintype V₀] [Fintype V₁]
    {H : SimpleGraph W} (hH : ∀ w : W, ∃ w', H.Adj w w') (G₀ : SimpleGraph V₀) (f : V₀ ↪ V₁) :
    (G₀.map f).copyCount H = G₀.copyCount H := by
  let _ : Fintype W := Fintype.ofFinite W; classical
  rw [copyCount_eq_card_image_copyToSubgraph, copyCount_eq_card_image_copyToSubgraph]
  let φ : G₀.Subgraph → (G₀.map f).Subgraph := Subgraph.map (mapHom G₀ f)
  have hφ : Function.Injective φ := fun _ _ h ↦ Subgraph.ext (Set.ext fun v ↦ by
      simpa [φ, Subgraph.map_verts, f.injective.eq_iff] using
        Set.ext_iff.mp (congrArg Subgraph.verts h) (f v))
    (funext₂ fun u w ↦ propext <| by
      simpa [φ, Subgraph.map_adj, Relation.map_apply, f.injective.eq_iff] using
        congrFun (congrFun (congrArg Subgraph.Adj h) (f u)) (f w))
  have himg : ((univ : Finset (Copy H G₀)).image Copy.toSubgraph).image φ =
      (univ : Finset (Copy H (G₀.map f))).image Copy.toSubgraph := by
    ext B; simp only [mem_image, mem_univ, true_and]; constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨copyEquiv hH G₀ f c, Subgraph.map_comp ⊤ c.toHom (mapHom G₀ f)⟩
    · rintro ⟨c', rfl⟩; let c := (copyEquiv hH G₀ f).symm c'; refine ⟨c.toSubgraph, ⟨c, rfl⟩, ?_⟩
      conv_rhs => rw [← (copyEquiv hH G₀ f).apply_symm_apply c']
      exact (Subgraph.map_comp ⊤ c.toHom (mapHom G₀ f)).symm
  rw [← himg, card_image_of_injective _ hφ]

/-- Largest prime power `q` with `(t - 1) ∣ (q - 1)` and `(q ^ 2 - 1) / (t - 1) ≤ n`. -/
def furediPrimePower (n t : ℕ) : ℕ :=
  sSup {q : ℕ | IsPrimePow q ∧ (t - 1) ∣ (q - 1) ∧ (q ^ 2 - 1) / (t - 1) ≤ n}

/-- Definitional expansion of `SimpleGraph.furediPrimePower`. -/
theorem furediPrimePower_def (n t : ℕ) : furediPrimePower n t =
    sSup {q : ℕ | IsPrimePow q ∧ (t - 1) ∣ (q - 1) ∧ (q ^ 2 - 1) / (t - 1) ≤ n} := by
  unfold furediPrimePower; rfl

private abbrev qSet (n t : ℕ) : Set ℕ :=
  {q : ℕ | IsPrimePow q ∧ (t - 1) ∣ (q - 1) ∧ (q ^ 2 - 1) / (t - 1) ≤ n}

private lemma sub_one_pos {t : ℕ} (ht : 2 ≤ t) : (0 : ℝ) < (t : ℝ) - 1 := by
  linarith [show (2 : ℝ) ≤ t from Nat.ofNat_le_cast.mpr ht]

private lemma le_of_mem_qSet {n t q : ℕ} (ht : 2 ≤ t) (hq : q ∈ qSet n t) : q ≤ n := by
  rcases hq with ⟨hqp, ⟨k, hk⟩, hle⟩
  have hq2 : 2 ≤ q := by have := hqp.ne_zero; have := hqp.ne_one; omega
  have hk1 : 1 ≤ k := by rcases eq_or_ne k 0 with rfl | _ <;> omega
  have hsq : q ^ 2 - 1 = (t - 1) * (k * (q + 1)) := by
    rw [show q ^ 2 - 1 = (q - 1) * (q + 1) by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring, hk, mul_assoc]
  rw [hsq, Nat.mul_div_cancel_left _ (by omega : 0 < t - 1)] at hle; nlinarith

private lemma bdd_qSet (n : ℕ) {t : ℕ} (ht : 2 ≤ t) : BddAbove (qSet n t) :=
  ⟨n, fun _ hq ↦ le_of_mem_qSet ht hq⟩

private lemma qPow_mem {n t : ℕ} (ht : 2 ≤ t) (hex : (qSet n t).Nonempty) :
    furediPrimePower n t ∈ qSet n t := Nat.sSup_mem hex (bdd_qSet n ht)

/-- Upper bound `furediPrimePower n t ≤ n` for all `t ≥ 2`. -/
theorem furediPrimePower_le (n : ℕ) {t : ℕ} (ht : 2 ≤ t) : furediPrimePower n t ≤ n := by
  by_cases hne : (qSet n t).Nonempty
  · exact csSup_le hne fun _ hq ↦ le_of_mem_qSet ht hq
  · rw [furediPrimePower_def, show {q | _} = ∅ from Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Whenever `furediPrimePower n t` is a prime power (`t ≥ 2`), it is admissible. -/
theorem furediPrimePower_mem_of_isPrimePow {n t : ℕ} (ht : 2 ≤ t)
    (hq : IsPrimePow (furediPrimePower n t)) :
    (t - 1) ∣ (furediPrimePower n t - 1) ∧ ((furediPrimePower n t) ^ 2 - 1) / (t - 1) ≤ n := by
  rcases (qSet n t).eq_empty_or_nonempty with hemp | hne; swap; · exact (qPow_mem ht hne).2
  exfalso; exact not_isPrimePow_zero ((show furediPrimePower n t = 0 by
    rw [furediPrimePower]; dsimp [qSet] at hemp; rw [hemp, _root_.sSup_empty]; rfl) ▸ hq)

open scoped NumberField in
private lemma exists_prime_ap {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ m ∣ (p - 1) ∧ c * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let _ : NeZero m := ⟨by omega⟩
  let S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 | Ideal.absNorm 𝔭.asIdeal % m = 1 % m}
  let pcnt := TauCeti.primeCount ℚ S; let L (x : ℝ) := x / log x
  have hPNT : Tendsto (fun x ↦ pcnt x / L x) atTop (𝓝 (m.totient : ℝ)⁻¹) :=
    NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp <|
      NumberField.Set.hasNaturalDensity_iff_isLittleO_logIntegral.mpr <|
        NumberField.Chebotarev.primeCount_primesCongruent_sub_mul_logIntegral_isLittleO
          m 1 (by simp)
  have hlog : Tendsto (fun x : ℝ ↦ log (c * x) / log x) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ 1 + log c / log x) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_atTop)
    rw [add_zero] at h0; refine h0.congr' ?_; filter_upwards [eventually_ge_atTop 2] with x hx
    rw [log_mul hc0.ne' (by linarith), add_div, div_self (log_pos (by linarith)).ne', add_comm]
  have hc_term : Tendsto (fun x ↦ pcnt (c * x) / L x) atTop (𝓝 (c * (m.totient : ℝ)⁻¹)) := by
    have hprod := ((hPNT.comp (tendsto_id.const_mul_atTop hc0)).div hlog one_ne_zero).const_mul c
    rw [div_one] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx2 : 2 ≤ c * x := (mul_div_cancel₀ 2 hc0.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) hc0.le)
    dsimp only [L, Function.comp_def, id, Pi.div_apply]
    field_simp [hc0.ne', show x ≠ 0 by linarith, (log_pos (by linarith : 1 < x)).ne',
      (log_pos (by linarith : 1 < c * x)).ne']
  have hd_pos : 0 < (m.totient : ℝ)⁻¹ - c * (m.totient : ℝ)⁻¹ := by
    have := Nat.totient_pos.mpr hm
    rw [show (m.totient : ℝ)⁻¹ - c * (m.totient : ℝ)⁻¹ = (1 - c) * (m.totient : ℝ)⁻¹ by ring]
    exact mul_pos (sub_pos.mpr hc1) (by positivity)
  filter_upwards [eventually_ge_atTop (max 2 (2 / c)), ((hPNT.sub hc_term).congr fun _ ↦
    (sub_div _ _ _).symm).eventually (lt_mem_nhds hd_pos)] with x hx hpos
  have hx2 := (le_max_left _ _).trans hx
  have hL : 0 < L x := div_pos (by linarith) (log_pos (by linarith))
  have hnum : 0 < pcnt x - pcnt (c * x) := by
    have := mul_pos hpos hL; rwa [div_mul_cancel₀ _ hL.ne'] at this
  dsimp only [pcnt] at hnum; rw [TauCeti.primeCount_eq_card, TauCeti.primeCount_eq_card] at hnum
  obtain ⟨v, hv_hi, hv_lo⟩ := exists_mem_notMem_of_card_lt_card (show
    #((TauCeti.primesLE ℚ (c * x)).filter (· ∈ S)) < #((TauCeti.primesLE ℚ x).filter (· ∈ S)) by
      exact_mod_cast sub_pos.mp hnum)
  simp only [mem_filter, TauCeti.mem_normLE] at hv_hi hv_lo
  set p := Rat.HeightOneSpectrum.natGenerator v
  have hp_norm : Ideal.absNorm v.asIdeal = p := Rat.HeightOneSpectrum.absNorm_asIdeal v
  have hp_prime : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v
  have hdvd : m ∣ (p - 1) := by
    rcases eq_or_lt_of_le hm with rfl | hm2; · exact one_dvd _
    have hp_mod : p % m = 1 % m := hp_norm ▸ hv_hi.2; rw [Nat.mod_eq_of_lt hm2] at hp_mod
    exact ⟨p / m, by have := hp_prime.pos; have := Nat.div_add_mod p m; omega⟩
  exact ⟨p, hp_prime, hdvd, lt_of_not_ge fun hle ↦ hv_lo ⟨hp_norm.symm ▸ hle, hv_hi.2⟩,
    hp_norm ▸ hv_hi.1⟩

private lemma sq_div_le {n t p : ℕ} (ht : 2 ≤ t)
    (hp_hi : (p : ℝ) ≤ sqrt (((t : ℝ) - 1) * (n : ℝ))) : (p ^ 2 - 1) / (t - 1) ≤ n := by
  have hsq : p ^ 2 ≤ (t - 1) * n := (Nat.cast_le (α := ℝ)).mp <| by
    have := (pow_le_pow_left₀ (Nat.cast_nonneg p) hp_hi 2).trans_eq
      (sq_sqrt (mul_nonneg (sub_one_pos ht).le (Nat.cast_nonneg n)))
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)]; linarith
  exact Nat.div_le_of_le_mul ((Nat.sub_le _ _).trans hsq)

/-- For every `t ≥ 2`, eventually in `n` the prime power `furediPrimePower n t` is admissible. -/
theorem eventually_isPrimePow_furediPrimePower {t : ℕ} (ht : 2 ≤ t) :
    ∀ᶠ n : ℕ in atTop, IsPrimePow (furediPrimePower n t) ∧ (t - 1) ∣ (furediPrimePower n t - 1) ∧
      ((furediPrimePower n t) ^ 2 - 1) / (t - 1) ≤ n := by
  have hx :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_one_pos ht))
  filter_upwards [hx.eventually (exists_prime_ap (m := t - 1) (by omega) (c := 1 / 2)
    (by norm_num) (by norm_num))] with n ⟨p, hp, hdvd, _, hp_hi⟩
  exact qPow_mem ht ⟨p, hp.isPrimePow, hdvd, sq_div_le ht hp_hi⟩

/-- For every `t ≥ 2`, `furediPrimePower n t / √((t - 1) n) → 1` as `n → ∞`. -/
theorem tendsto_furediPrimePower_div_sqrt {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ ↦ (furediPrimePower n t : ℝ) / sqrt (((t : ℝ) - 1) * (n : ℝ)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε; have ht_pos := sub_one_pos ht
  let sN (n : ℕ) := sqrt (((t : ℝ) - 1) * (n : ℝ))
  have hx := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht_pos)
  have hup : ∀ᶠ n : ℕ in atTop, (1 : ℝ) + 1 / (n : ℝ) < (1 + ε) ^ 2 := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1; exact h1.eventually (gt_mem_nhds (by nlinarith))
  filter_upwards [eventually_ge_atTop 1, hx.eventually (exists_prime_ap (m := t - 1) (by omega)
    (c := max (1 / 2) (1 - ε / 2)) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    (max_lt (by norm_num) (by linarith))), hup] with n hn1 ⟨p, hp, hdvd, hp_lo, hp_hi⟩ hex_up
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hden := sqrt_pos.mpr (mul_pos ht_pos hn_pos); have hp_mem : p ∈ qSet n t :=
    ⟨hp.isPrimePow, hdvd, sq_div_le ht hp_hi⟩
  have hlo : 1 - ε < (furediPrimePower n t : ℝ) / sN n :=
    (lt_of_lt_of_le (by linarith) (le_max_right _ _)).trans <|
      ((lt_div_iff₀ hden).mpr hp_lo).trans_le
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_csSup (bdd_qSet n ht) hp_mem)) hden.le)
  have hq_sq_lt : (furediPrimePower n t : ℝ) ^ 2 < ((1 + ε) * sN n) ^ 2 := by
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < t - 1)).mp
      (Nat.lt_succ_of_le (qPow_mem ht ⟨p, hp_mem⟩).2.2)
    rw [Nat.succ_eq_add_one, Nat.mul_comm] at hlt
    have hq_nat : (furediPrimePower n t) ^ 2 ≤ (t - 1) * (n + 1) := by omega
    have hq_r : (furediPrimePower n t : ℝ) ^ 2 ≤ ((t : ℝ) - 1) * ((n : ℝ) + 1) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ t)] using (Nat.cast_le (α := ℝ)).mpr hq_nat
    have hmul := mul_lt_mul_of_pos_left hex_up (pow_pos hden 2)
    have heq : sN n ^ 2 * (1 + 1 / (n : ℝ)) = ((t : ℝ) - 1) * ((n : ℝ) + 1) := by
      rw [sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
    nlinarith
  have hhi := (div_lt_iff₀ hden).mpr (lt_of_pow_lt_pow_left₀ 2 (by positivity) hq_sq_lt)
  rw [Real.dist_eq, abs_lt]; exact ⟨by dsimp [sN] at hlo; linarith, by linarith⟩

/-- Finite field `K` (`|K| = furediPrimePower n t`) and `FurediVertex K (t - 1) ↪ Fin n`. -/
theorem exists_furediField_embedding {n t : ℕ} (ht : 2 ≤ t)
    (hq : IsPrimePow (furediPrimePower n t)) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : FurediVertex K (t - 1) ↪ Fin n),
      Fintype.card K = furediPrimePower n t := by
  set q := furediPrimePower n t; set p := q.minFac; set k := q.factorization p
  let _ : Fact p.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  let instFT : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcardK : @Fintype.card (GaloisField p k) instFT = q := by
    have hk : k ≠ 0 := fun h0 ↦ hq.ne_one <| by
      have hpow := hq.minFac_pow_factorization_eq; dsimp only [k, p] at h0
      rw [← hpow, h0, pow_zero]
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk, hq.minFac_pow_factorization_eq]
  obtain ⟨hdvd, hle⟩ := furediPrimePower_mem_of_isPrimePow ht hq
  exact ⟨GaloisField p k, inferInstance, instFT, (Fintype.equivFinOfCardEq
    (by rw [card_furediVertex _ (hcardK ▸ hdvd), hcardK])).toEmbedding.trans
      (Fin.castLEEmb hle), hcardK⟩

/-- Füredi's `n`-vertex algebraic $K_{2, t}$-free graph on `Fin n`. -/
def furediGraph (n t : ℕ) : SimpleGraph (Fin n) :=
  if h : 2 ≤ t ∧ IsPrimePow (furediPrimePower n t) then
    let d := exists_furediField_embedding h.1 h.2
    (@furediFieldGraph d.choose d.choose_spec.choose (t - 1)).map
      d.choose_spec.choose_spec.choose_spec.choose else ⊥

/-- Definitional expansion of `SimpleGraph.furediGraph`. -/
theorem furediGraph_def (n t : ℕ) : furediGraph n t =
    if h : 2 ≤ t ∧ IsPrimePow (furediPrimePower n t) then
      let d := exists_furediField_embedding h.1 h.2
      (@furediFieldGraph d.choose d.choose_spec.choose (t - 1)).map
        d.choose_spec.choose_spec.choose_spec.choose else ⊥ := by unfold furediGraph; rfl

/-- Bridge realizing `furediGraph n t` as `(furediFieldGraph K (t - 1)).map f` (`|K| = q`). -/
theorem exists_field_embedding_furediGraph {n t : ℕ} (ht : 2 ≤ t)
    (hq : IsPrimePow (furediPrimePower n t)) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (f : FurediVertex K (t - 1) ↪ Fin n),
      Fintype.card K = furediPrimePower n t ∧
        furediGraph n t = (furediFieldGraph K (t - 1)).map f := by
  let d := exists_furediField_embedding ht hq
  refine ⟨d.choose, d.choose_spec.choose, d.choose_spec.choose_spec.choose,
    d.choose_spec.choose_spec.choose_spec.choose,
    d.choose_spec.choose_spec.choose_spec.choose_spec, ?_⟩
  rw [furediGraph_def]; split_ifs with h; exacts [rfl, absurd ⟨ht, hq⟩ h]

/-- For every `n : ℕ` and every `t ≥ 2`, `furediGraph n t` is $K_{2, t}$-free. -/
theorem free_completeBipartiteGraph_two_furediGraph (n : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free (furediGraph n t) := by
  by_cases hq : IsPrimePow (furediPrimePower n t)
  · obtain ⟨K, _, _, f, -, hG⟩ := exists_field_embedding_furediGraph ht hq
    have hno_iso : ∀ w : Fin 2 ⊕ Fin t, ∃ w', (K2t t).Adj w w' := by
      rintro (_ | _) <;> [exact ⟨.inr ⟨0, by omega⟩, by simp⟩; exact ⟨.inl 0, by simp⟩]
    rw [hG]; exact (free_map_iff_of_forall_exists_adj hno_iso _ f).mpr
      (free_completeBipartiteGraph_two_furediFieldGraph K ht)
  · have hbot : furediGraph n t = ⊥ := by
      rw [furediGraph_def]; split_ifs with h; exacts [absurd h.2 hq, rfl]
    rw [hbot]; exact free_bot fun h ↦ absurd (by simp [completeBipartiteGraph_adj] :
      (K2t t).Adj (.inl 0) (.inr ⟨0, by omega⟩)) (by dsimp [K2t]; rw [h]; simp)

private def doubleCover {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj | .inl u, .inr v => G.Adj u v | .inr v, .inl u => G.Adj u v | _, _ => False
  symm := ⟨by rintro (_|_) (_|_) h <;> exact h⟩; loopless := ⟨by rintro (_|_) h <;> exact h⟩

/-- General $K_{2, t}$-free bound (`t ≥ 1`): `2 * #G.edgeFinset ≤ √(t - 1) * |V| * √|V| + |V|`. -/
theorem two_mul_card_edgeFinset_le_of_free_completeBipartiteGraph_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) : 2 * (#G.edgeFinset : ℝ) ≤
      sqrt ((t : ℝ) - 1) * (Fintype.card V : ℝ) * sqrt (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) := by
  classical
  have hBG : doubleCover G ≤ completeBipartiteGraph V V := by
    rintro (u | v) (u' | v') h <;> simp [doubleCover, completeBipartiteGraph_adj] at h ⊢
  have hnb_l (u : V) : (doubleCover G).neighborFinset (.inl u) =
      (G.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (_ | _) <;> { rw [mem_neighborFinset]; simp [doubleCover] }
  have hnb_r (v : V) : (doubleCover G).neighborFinset (.inr v) =
      (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (_ | _) <;> { rw [mem_neighborFinset]; simp [doubleCover, adj_comm] }
  have hdisj (u v : V) :
      (doubleCover G).neighborFinset (.inl u) ∩ (doubleCover G).neighborFinset (.inr v) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro (_ | _) h <;>
      { rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at h; simp [doubleCover] at h }
  have hBedges : #(doubleCover G).edgeFinset = 2 * #G.edgeFinset := by
    rw [← sum_degree_inl_eq_card_edgeFinset hBG, ← G.sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl fun u _ ↦ by rw [← (doubleCover G).card_neighborFinset_eq_degree,
      ← G.card_neighborFinset_eq_degree, hnb_l, card_map]
  have hcnG := (completeBipartiteGraph_two_free_iff ht).mp hfree
  have hBfree : (K2t t).Free (doubleCover G) := by
    rw [completeBipartiteGraph_two_free_iff ht]; rintro (u₁ | v₁) (u₂ | v₂) hne
    · rw [hnb_l, hnb_l, ← map_inter, card_map]; exact hcnG fun h ↦ hne (congrArg Sum.inl h)
    · rw [hdisj]; exact Nat.zero_le _
    · rw [inter_comm, hdisj]; exact Nat.zero_le _
    · rw [hnb_r, hnb_r, ← map_inter, card_map]; exact hcnG fun h ↦ hne (congrArg Sum.inr h)
  have hbound := card_edgeFinset_le_of_free_completeBipartiteGraph_two ht hBG hBfree
  rwa [hBedges, Nat.cast_mul, Nat.cast_ofNat] at hbound

/-- Upper bound `2 * ex(n, K_{2, t}) ≤ √(t - 1) * n * √n + n` for all `n : ℕ` and `t ≥ 1`. -/
theorem two_mul_extremalNumber_completeBipartiteGraph_two_le (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    2 * (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
      sqrt ((t : ℝ) - 1) * (n : ℝ) * sqrt (n : ℝ) + (n : ℝ) := by
  have hle : (extremalNumber (Fintype.card (Fin n)) (K2t t) : ℝ) ≤
      (sqrt ((t : ℝ) - 1) * (n : ℝ) * sqrt (n : ℝ) + (n : ℝ)) / 2 := by
    rw [extremalNumber_le_iff_of_nonneg _ (by positivity)]; intro G _ hfree
    have h := two_mul_card_edgeFinset_le_of_free_completeBipartiteGraph_two ht hfree
    rw [Fintype.card_fin] at h; linarith
  rw [Fintype.card_fin] at hle; linarith

/-- **Füredi's Asymptotic Theorem** (`ex(n, K_{2, t}) / n ^ (3 / 2) → √(t - 1) / 2`, `t ≥ 2`). -/
theorem tendsto_extremalNumber_completeBipartiteGraph_two_div_rpow {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ ↦ (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) /
      (n : ℝ) ^ ((3 : ℝ) / 2)) atTop (𝓝 (sqrt ((t : ℝ) - 1) / 2)) := by
  let t1 : ℝ := (t : ℝ) - 1; have ht_pos : 0 < t1 := sub_one_pos ht; let st := sqrt t1
  have herr (c : ℝ) : Tendsto (fun n : ℕ ↦ c / (2 * sqrt (n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using (tendsto_inv_atTop_zero.comp
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (c / 2)
  have hlo_t : Tendsto (fun n : ℕ ↦ (st / 2) * ((furediPrimePower n t : ℝ) /
      sqrt (t1 * (n : ℝ))) ^ 3 - 3 / (2 * sqrt (n : ℝ))) atTop (𝓝 (st / 2)) := by
    have h0 := (((tendsto_furediPrimePower_div_sqrt ht).pow 3).const_mul (st / 2)).sub (herr 3)
    rwa [one_pow, mul_one, sub_zero] at h0
  have hhi_t : Tendsto (fun n : ℕ ↦ st / 2 + 1 / (2 * sqrt (n : ℝ))) atTop (𝓝 (st / 2)) := by
    simpa using tendsto_const_nhds.add (herr 1)
  have hsq : Tendsto (fun n : ℕ ↦ (extremalNumber n (K2t t) : ℝ) / ((n : ℝ) * sqrt (n : ℝ)))
      atTop (𝓝 (sqrt ((t : ℝ) - 1) / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, eventually_isPrimePow_furediPrimePower ht]
        with n hn1 ⟨hq, hdvd, _⟩
      classical
      obtain ⟨K, _, _, f, hKcard, hG⟩ := exists_field_embedding_furediGraph ht hq
      set q := furediPrimePower n t; set m := Fintype.card (FurediVertex K (t - 1))
      set ex := extremalNumber n (K2t t); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hex_ge : #(fG K (t - 1)).edgeFinset ≤ ex := by
        have h1 := card_edgeFinset_le_extremalNumber
          (hG ▸ free_completeBipartiteGraph_two_furediGraph n ht); rw [Fintype.card_fin] at h1
        exact (by convert (card_edgeFinset_map f (fG K (t - 1))).symm :
          #(fG K (t - 1)).edgeFinset = _).trans_le h1
      have h1 : (q : ℝ) ^ 3 ≤ 2 * t1 * (ex : ℝ) + 3 * t1 * (n : ℝ) := by
        have hm := mul_card_furediVertex K (hKcard ▸ hdvd); rw [hKcard] at hm
        have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq.ne_zero)
        have hm_r : t1 * (m : ℝ) = (q : ℝ) ^ 2 - 1 := by
          simpa [t1, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub hq1] using
            congrArg (Nat.cast (R := ℝ)) hm
        have he_r : ((m : ℝ) - 2) * (q : ℝ) ≤ 2 * (ex : ℝ) := by
          have h2 := le_two_mul_card_edgeFinset_furediFieldGraph K (t - 1); rw [hKcard] at h2
          have he2 : ((m - 2 : ℕ) : ℝ) * (q : ℝ) ≤ 2 * (ex : ℝ) := by
            exact_mod_cast h2.trans (Nat.mul_le_mul_left 2 hex_ge)
          exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (by
            exact_mod_cast (by omega : m ≤ m - 2 + 2))) (Nat.cast_nonneg q)).trans he2
        have h1 := mul_le_mul_of_nonneg_left he_r ht_pos.le
        have hqn : (q : ℝ) ≤ n := Nat.cast_le.mpr (furediPrimePower_le n ht)
        have ht1_ge : 1 ≤ t1 := by
          dsimp only [t1]; linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
        have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q; nlinarith
      have hcube : (st / 2) * ((q : ℝ) / sqrt (t1 * (n : ℝ))) ^ 3 *
          (2 * t1 * ((n : ℝ) * sqrt (n : ℝ))) = (q : ℝ) ^ 3 := by
        dsimp only [st]; rw [sqrt_mul ht_pos.le, div_pow, mul_pow,
          show sqrt t1 ^ 3 = t1 * sqrt t1 by rw [pow_succ _ 2, sq_sqrt ht_pos.le],
          show sqrt (n : ℝ) ^ 3 = (n : ℝ) * sqrt (n : ℝ) by rw [pow_succ _ 2, sq_sqrt hn_pos.le]]
        field_simp [ht_pos.ne', hn_pos.ne', (sqrt_pos.mpr ht_pos).ne', (sqrt_pos.mpr hn_pos).ne']
      have h3n : 3 / (2 * sqrt (n : ℝ)) * (2 * t1 * ((n : ℝ) * sqrt (n : ℝ))) = 3 * t1 * n := by
        field_simp [(sqrt_pos.mpr hn_pos).ne']
      rw [le_div_iff₀ (by positivity)]
      have hmul : (st / 2 * ((q : ℝ) / sqrt (t1 * (n : ℝ))) ^ 3 - 3 / (2 * sqrt (n : ℝ))) *
          (2 * t1 * ((n : ℝ) * sqrt (n : ℝ))) ≤ 2 * t1 * (ex : ℝ) := by
        rw [sub_mul, hcube, h3n]; linarith
      exact le_of_mul_le_mul_left (by linarith : (2 * t1) * _ ≤ (2 * t1) * _) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; rw [div_le_iff₀ (by positivity)]
      have hup := two_mul_extremalNumber_completeBipartiteGraph_two_le n (by omega : 1 ≤ t)
      have hgi : (st / 2 + 1 / (2 * sqrt (n : ℝ))) * (2 * ((n : ℝ) * sqrt (n : ℝ))) =
          st * (n : ℝ) * sqrt (n : ℝ) + (n : ℝ) := by field_simp [(sqrt_pos.mpr hn_pos).ne']
      dsimp only [st, t1] at hgi; linarith
  refine hsq.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    rpow_add (Nat.cast_pos.mpr hn1), rpow_one]

/-- Asymptotic equivalence `ex(n, K_{2, t}) ~ (√(t - 1) * n ^ (3 / 2)) / 2` (`t ≥ 2`). -/
theorem extremalNumber_completeBipartiteGraph_two_isEquivalent {t : ℕ} (ht : 2 ≤ t) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ))
      (fun n : ℕ ↦ sqrt ((t : ℝ) - 1) * (n : ℝ) ^ ((3 : ℝ) / 2) / 2) := by
  have ht_pos := sub_one_pos ht
  have hc_ne : sqrt ((t : ℝ) - 1) / 2 ≠ 0 := (div_pos (sqrt_pos.mpr ht_pos) two_pos).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_ge_atTop 1] with n hn1; exact (div_pos (mul_pos
      (sqrt_pos.mpr ht_pos) (rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)) two_pos).ne')]
  have htend := (tendsto_extremalNumber_completeBipartiteGraph_two_div_rpow ht).div_const
    (sqrt ((t : ℝ) - 1) / 2); rw [div_self hc_ne] at htend; refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1; simp only [Pi.div_apply]
  field_simp [hc_ne, (rpow_pos_of_pos (Nat.cast_pos.mpr hn1) ((3 : ℝ) / 2)).ne']

/-- Local primality witness `Nat.Prime 3` for small-field `FurediVertex` examples. -/
local instance instFurediFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Local primality witness `Nat.Prime 5` for small-field `furediFieldGraph` examples. -/
local instance instFurediFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `𝔽₃` with `s = 2`, `FurediVertex (ZMod 3) 2` has `(3 ^ 2 - 1) / 2 = 4` vertices. -/
theorem card_furediVertex_zmod_three_two : Fintype.card (FurediVertex (ZMod 3) 2) = 4 := by
  rw [card_furediVertex (ZMod 3) (by rw [ZMod.card]), ZMod.card]; decide

/-- Over `𝔽₅` with `t = 3` (`s = 2`), `furediFieldGraph (ZMod 5) 2` is $K_{2, 3}$-free. -/
theorem free_completeBipartiteGraph_two_three_furediFieldGraph_zmod_five :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Free (furediFieldGraph (ZMod 5) 2) :=
  free_completeBipartiteGraph_two_furediFieldGraph (ZMod 5) (t := 3) (by decide)

/-- Over `𝔽₅` (`s = 2`), `furediFieldGraph (ZMod 5) 2` has `≥ 25` edges on `12` vertices. -/
theorem twenty_five_le_card_edgeFinset_furediFieldGraph_zmod_five_two
    [DecidableRel (furediFieldGraph (ZMod 5) 2).Adj] :
    25 ≤ #(furediFieldGraph (ZMod 5) 2).edgeFinset := by
  have hcard : Fintype.card (FurediVertex (ZMod 5) 2) = 12 := by
    rw [card_furediVertex (ZMod 5) (by rw [ZMod.card]; decide), ZMod.card]; decide
  have hle := le_two_mul_card_edgeFinset_furediFieldGraph (ZMod 5) 2
  rw [hcard, ZMod.card] at hle; omega
end SimpleGraph
