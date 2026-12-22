module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineDichotomy
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Bukh–Conlon Random Algebraic Lower Bound

Pure-proof under standard Lean axioms of the Bukh–Conlon random algebraic Turán lower bound for
rooted powers of balanced
rooted graphs (`SimpleGraph.exists_le_extremalNumber_rootedPower` and
`SimpleGraph.rpow_isBigO_extremalNumber_rootedPower`), plus a `[Nontrivial]` witness on
`(completeGraph (Fin 2), {0})`, via Lagrange interpolation on `MvPolynomial.restrictTotalDegree`,
Chebyshev edge concentration, first-occurrence profile `p`-th moment bounds, Rabinowitsch +
Lang–Weil hypersurface dichotomy, root-edge deletion, and Bertrand's postulate.
-/

@[expose] public section

open Asymptotics Filter Finset MvPolynomial

namespace SimpleGraph

namespace BukhConlonAux

/-! ### Step 1: Bounded-Degree Polynomial Space and `r`-Wise Independence -/

private abbrev PolySpace (b d : ℕ) (F : Type*) [CommSemiring F] : Type _ :=
  MvPolynomial.restrictTotalDegree (Fin b ⊕ Fin b) F d

private noncomputable instance instFintypePolySpace (b d : ℕ) (F : Type*) [Field F] [Fintype F] :
    Fintype (PolySpace b d F) :=
  @Fintype.ofFinite (PolySpace b d F) (Module.finite_of_finite F)

private lemma card_subtype_notMem {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) :
    Fintype.card {v : V // v ∉ R} = #(Finset.univ \ R) := by
  rw [← Finset.card_univ]
  exact Finset.card_bij (fun s _ ↦ s.val) (fun s _ ↦ Finset.mem_sdiff.mpr ⟨mem_univ _, s.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, mem_univ _, rfl⟩)

private noncomputable def evalPointsLM (b d : ℕ) (F : Type*) [CommSemiring F] {r : ℕ}
    (z : Fin r → (Fin b ⊕ Fin b → F)) : PolySpace b d F →ₗ[F] (Fin r → F) where
  toFun P i := MvPolynomial.eval (z i) P.val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Algebra.smul_def]

/-- Lagrange interpolation surjectivity on `PolySpace b d F` for `r ≤ d + 1` distinct points. -/
private lemma evalPointsLM_surjective {b d : ℕ} {F : Type*} [Field F] {r : ℕ} (hr : r ≤ d + 1)
    {z : Fin r → (Fin b ⊕ Fin b → F)} (hz : Function.Injective z) :
    Function.Surjective (evalPointsLM b d F z) := by
  classical
  intro y
  have hdiff (i j : Fin r) (hij : i ≠ j) : ∃ c : Fin b ⊕ Fin b, z i c ≠ z j c := by
    by_contra! hall; exact hij (hz (funext hall))
  let factor (i : Fin r) (j : {j : Fin r // j ≠ i}) : MvPolynomial (Fin b ⊕ Fin b) F :=
    let c := (hdiff i j.val j.property.symm).choose; C (z i c - z j.val c)⁻¹ * (X c - C (z j.val c))
  let lagr (i : Fin r) := ∏ j : {j : Fin r // j ≠ i}, factor i j
  have hlagr_deg (i : Fin r) : (lagr i).totalDegree ≤ d := by
    refine (totalDegree_finsetProd _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ (?_ : (factor i j).totalDegree ≤ 1)).trans <| by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add, sub_eq_add_neg]
    exact (totalDegree_add _ _).trans
      (max_le (by simp [totalDegree_X]) (by simp [totalDegree_neg, totalDegree_C]))
  have hlagr_diag (i : Fin r) : MvPolynomial.eval (z i) (lagr i) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun j _ ↦ by
      simp only [factor, map_mul, eval_C, map_sub, eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hdiff i j.val j.property.symm).choose_spec)
  have hlagr_off {i k : Fin r} (hki : k ≠ i) : MvPolynomial.eval (z k) (lagr i) = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (mem_univ (⟨k, hki⟩ : {j : Fin r // j ≠ i})) (by simp [factor])
  refine ⟨∑ i : Fin r, y i • ⟨lagr i, (mem_restrictTotalDegree _ _ _).mpr (hlagr_deg i)⟩, ?_⟩
  ext k; simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalPointsLM,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k (fun i _ hik ↦ by rw [hlagr_off hik.symm, mul_zero])
    (fun hk ↦ False.elim (hk (mem_univ k))), hlagr_diag k, mul_one]

private lemma card_fiber_of_surjective {W U : Type*} [AddCommGroup W] [Fintype W]
    [AddCommGroup U] [Fintype U] [DecidableEq U] {L : W →+ U} (hL : Function.Surjective L) (y : U) :
    #(Finset.univ.filter fun w : W ↦ L w = y) * Fintype.card U = Fintype.card W := by
  classical
  have hfib_eq (y₁ y₂ : U) :
      #(Finset.univ.filter fun w : W ↦ L w = y₁) = #(Finset.univ.filter fun w : W ↦ L w = y₂) := by
    obtain ⟨w₁, rfl⟩ := hL y₁; obtain ⟨w₂, rfl⟩ := hL y₂
    exact Finset.card_bij (fun w _ ↦ w - w₁ + w₂) (fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2])
      (fun _ _ _ _ hab ↦ sub_left_injective (add_right_cancel hab))
      (fun w hw ↦ ⟨w - w₂ + w₁, by simp [(Finset.mem_filter.mp hw).2], by abel⟩)
  rw [show Fintype.card W = ∑ u : U, #(Finset.univ.filter fun w : W ↦ L w = u) by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := L) (t := Finset.univ)]
    exact fun _ _ ↦ mem_univ _,
    Finset.sum_congr rfl fun u _ ↦ hfib_eq u y, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]

private def algBipGraph {S₀ : Type*} {b d : ℕ} {F : Type*} [CommSemiring F]
    (ω : S₀ → PolySpace b d F) : SimpleGraph ((Fin b → F) ⊕ (Fin b → F)) where
  Adj
    | .inl x, .inr y => ∀ s : S₀, MvPolynomial.eval (Sum.elim x y) (ω s).val = 0
    | .inr y, .inl x => ∀ s : S₀, MvPolynomial.eval (Sum.elim x y) (ω s).val = 0
    | .inl _, .inl _ => False | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private instance instDecidableRelAlgBipGraph {S₀ : Type*} [Fintype S₀] {b d : ℕ} {F : Type*}
    [CommSemiring F] [DecidableEq F] (ω : S₀ → PolySpace b d F) :
    DecidableRel (algBipGraph ω).Adj
  | .inl x, .inr y => inferInstanceAs (Decidable (∀ s : S₀, eval (Sum.elim x y) (ω s).val = 0))
  | .inr y, .inl x => inferInstanceAs (Decidable (∀ s : S₀, eval (Sum.elim x y) (ω s).val = 0))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Exact `r`-edge joint zero-locus fiber count (`r ≤ d + 1`) across `Ω = S₀ → PolySpace b d F`. -/
private lemma card_filter_algBipGraph_adj_mul {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {b d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ} (hr : r ≤ d + 1)
    {pts : Fin r → (Fin b → F) × (Fin b → F)} (hpts : Function.Injective pts) :
    #(Finset.univ.filter fun ω : S₀ → PolySpace b d F ↦
        ∀ i : Fin r, (algBipGraph ω).Adj (.inl (pts i).1) (.inr (pts i).2)) *
      (Fintype.card F) ^ (Fintype.card S₀ * r) = Fintype.card (S₀ → PolySpace b d F) := by
  classical
  let z : Fin r → (Fin b ⊕ Fin b → F) := fun i ↦ Sum.elim (pts i).1 (pts i).2
  have hz : Function.Injective z := fun i j hij ↦ hpts <| Prod.ext
    (funext fun c ↦ congrFun hij (.inl c)) (funext fun c ↦ congrFun hij (.inr c))
  let L : (S₀ → PolySpace b d F) →+ (S₀ → Fin r → F) :=
    AddMonoidHom.mk' (fun ω s ↦ evalPointsLM b d F z (ω s)) (fun _ _ ↦ by ext s i; simp [map_add])
  have hL : Function.Surjective L := fun g ↦ by
    choose ω hω using fun s : S₀ ↦ evalPointsLM_surjective hr hz (g s); exact ⟨ω, funext hω⟩
  have hfib := card_fiber_of_surjective hL 0
  have hfilt : (Finset.univ.filter fun ω : S₀ → PolySpace b d F ↦
      ∀ i : Fin r, (algBipGraph ω).Adj (.inl (pts i).1) (.inr (pts i).2)) =
      Finset.univ.filter (fun ω ↦ L ω = 0) := by
    ext ω; simp only [Finset.mem_filter, mem_univ, true_and]
    change (∀ (i : Fin r) (s : S₀), eval (z i) (ω s).val = 0) ↔ L ω = 0
    simp only [funext_iff, Pi.zero_apply, L, AddMonoidHom.mk'_apply, evalPointsLM,
      LinearMap.coe_mk, AddHom.coe_mk]; exact forall_comm
  rwa [← hfilt, show Fintype.card (S₀ → Fin r → F) = (Fintype.card F) ^ (Fintype.card S₀ * r) by
    simp [Fintype.card_pi, ← pow_mul, mul_comm]] at hfib

/-! ### Step 2: Cross-Edge Moments and Chebyshev Concentration -/

private noncomputable def crossEdgeCount {S₀ : Type*} [Fintype S₀] {b d : ℕ} {F : Type*}
    [CommSemiring F] [Fintype F] [DecidableEq F] (ω : S₀ → PolySpace b d F) : ℕ :=
  #(Finset.univ.filter fun xy : (Fin b → F) × (Fin b → F) ↦
    (algBipGraph ω).Adj (.inl xy.1) (.inr xy.2))

private lemma crossEdgeCount_le_card_edgeFinset {S₀ : Type*} [Fintype S₀] {b d : ℕ} {F : Type*}
    [CommSemiring F] [Fintype F] [DecidableEq F] (ω : S₀ → PolySpace b d F) :
    crossEdgeCount ω ≤ #(algBipGraph ω).edgeFinset := by
  classical
  refine Finset.card_le_card_of_injOn (fun xy ↦ s(.inl xy.1, .inr xy.2))
    (fun _ hxy ↦ mem_edgeFinset.mpr (Finset.mem_filter.mp hxy).2) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ ?_)
  rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, _⟩
  · exact Prod.ext (Sum.inl.inj hx) (Sum.inr.inj hy)
  · cases hx

private lemma sum_crossEdgeCount_mul {S₀ : Type*} [Fintype S₀] [DecidableEq S₀] {b d : ℕ}
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (∑ ω : S₀ → PolySpace b d F, crossEdgeCount ω) * (Fintype.card F) ^ Fintype.card S₀ =
      Fintype.card (S₀ → PolySpace b d F) * (Fintype.card F) ^ (2 * b) := by
  classical
  rw [show ∑ ω : S₀ → PolySpace b d F, crossEdgeCount ω = ∑ xy : (Fin b → F) × (Fin b → F),
      #(Finset.univ.filter fun ω : S₀ → PolySpace b d F ↦
        (algBipGraph ω).Adj (.inl xy.1) (.inr xy.2)) by
    simp only [crossEdgeCount, Finset.card_filter]; exact Finset.sum_comm, Finset.sum_mul]
  have hterm (xy : (Fin b → F) × (Fin b → F)) :=
    card_filter_algBipGraph_adj_mul (S₀ := S₀) (b := b) (d := d) (F := F) (r := 1)
      (Nat.succ_le_succ (Nat.zero_le d)) (pts := fun _ ↦ xy) (fun i j _ ↦ Subsingleton.elim i j)
  simp only [mul_one, Fin.forall_fin_one] at hterm
  rw [Finset.sum_congr rfl fun xy _ ↦ hterm xy, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card ((Fin b → F) × (Fin b → F)) = (Fintype.card F) ^ (2 * b) by
      simp [two_mul, pow_add], mul_comm]

private lemma sum_crossEdgeCount_sq_mul_le {S₀ : Type*} [Fintype S₀] [DecidableEq S₀] {b d : ℕ}
    (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (∑ ω : S₀ → PolySpace b d F, (crossEdgeCount ω) ^ 2) *
        (Fintype.card F) ^ (2 * Fintype.card S₀) ≤
      Fintype.card (S₀ → PolySpace b d F) *
        ((Fintype.card F) ^ (2 * b) * (Fintype.card F) ^ Fintype.card S₀ +
          (Fintype.card F) ^ (4 * b)) := by
  classical
  let P := (Fin b → F) × (Fin b → F); let Ω := S₀ → PolySpace b d F
  set a := Fintype.card S₀; set q := Fintype.card F
  have hsq (ω : Ω) : (crossEdgeCount ω) ^ 2 =
      ∑ p : P × P, if (algBipGraph ω).Adj (.inl p.1.1) (.inr p.1.2) ∧
          (algBipGraph ω).Adj (.inl p.2.1) (.inr p.2.2) then 1 else 0 := by
    rw [sq, crossEdgeCount, Finset.card_filter, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by
      by_cases h1 : (algBipGraph ω).Adj (.inl p.1.1) (.inr p.1.2) <;>
        by_cases h2 : (algBipGraph ω).Adj (.inl p.2.1) (.inr p.2.2) <;> simp [h1, h2]
  simp_rw [hsq]; rw [Finset.sum_comm, Finset.sum_mul]
  have hterm (p : P × P) :
      (∑ ω : Ω, if (algBipGraph ω).Adj (.inl p.1.1) (.inr p.1.2) ∧
          (algBipGraph ω).Adj (.inl p.2.1) (.inr p.2.2) then 1 else 0) * q ^ (2 * a) ≤
        (if p.1 = p.2 then Fintype.card Ω * q ^ a else 0) + Fintype.card Ω := by
    by_cases hp : p.1 = p.2
    · have h1 := card_filter_algBipGraph_adj_mul (S₀ := S₀) (b := b) (d := d) (F := F) (r := 1)
        (by omega) (pts := fun _ ↦ p.1) (fun i j _ ↦ Subsingleton.elim i j)
      simp only [mul_one, Fin.forall_fin_one] at h1
      rw [ite_eq_left hp, show (∑ ω : Ω, if (algBipGraph ω).Adj (.inl p.1.1) (.inr p.1.2) ∧
            (algBipGraph ω).Adj (.inl p.2.1) (.inr p.2.2) then 1 else 0) =
          #(Finset.univ.filter fun ω : Ω ↦ (algBipGraph ω).Adj (.inl p.1.1) (.inr p.1.2)) by
        rw [← hp, Finset.card_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by simp,
        two_mul, pow_add, ← mul_assoc, h1]; exact Nat.le_add_right _ _
    · let pts : Fin 2 → P := ![p.1, p.2]
      have hpts : Function.Injective pts := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hp hij) |
          exact False.elim (hp hij.symm)
      have hcnt : (∑ ω : Ω, if (algBipGraph ω).Adj (.inl p.1.1) (.inr p.1.2) ∧
            (algBipGraph ω).Adj (.inl p.2.1) (.inr p.2.2) then 1 else 0) =
          #(Finset.univ.filter fun ω : Ω ↦
            ∀ i : Fin 2, (algBipGraph ω).Adj (.inl (pts i).1) (.inr (pts i).2)) := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.forall_fin_two, pts]
      rw [ite_eq_right hp, zero_add, hcnt, mul_comm 2 a]
      exact (card_filter_algBipGraph_adj_mul (S₀ := S₀) (b := b) (d := d) (F := F) (r := 2)
        (by omega) hpts).le
  refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rw [show Fintype.card P = q ^ (2 * b) by simp [P, q, two_mul, pow_add],
    show 4 * b = 2 * b + 2 * b by omega, pow_add]; ring

/-- Chebyshev concentration for `crossEdgeCount`: when `1 ≤ a ≤ b`, `1 ≤ d`, and `16 ≤ |F|`, at
most `1 / 4` of all `ω : S₀ → PolySpace b d F` have `2 * crossEdgeCount ω < |F| ^ (2b - a)`. -/
private lemma card_filter_low_crossEdgeCount_mul_four_le {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {b d : ℕ} (ha : 1 ≤ Fintype.card S₀) (hab : Fintype.card S₀ ≤ b) (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : 16 ≤ Fintype.card F) :
    4 * #(Finset.univ.filter fun ω : S₀ → PolySpace b d F ↦
        2 * (crossEdgeCount ω : ℝ) < (Fintype.card F : ℝ) ^ (2 * b - Fintype.card S₀)) ≤
      Fintype.card (S₀ → PolySpace b d F) := by
  classical
  set a := Fintype.card S₀; set q := Fintype.card F; set Ω := S₀ → PolySpace b d F
  set μ : ℝ := (q : ℝ) ^ (2 * b - a)
  have hqa_eq : μ * (q : ℝ) ^ a = (q : ℝ) ^ (2 * b) := by
    dsimp [μ]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hsum1 : ∑ ω : Ω, (crossEdgeCount ω : ℝ) = (Fintype.card Ω : ℝ) * μ := by
    have h1 : (∑ ω : Ω, (crossEdgeCount ω : ℝ)) * (q : ℝ) ^ a =
        (Fintype.card Ω : ℝ) * (q : ℝ) ^ (2 * b) := by
      exact_mod_cast sum_crossEdgeCount_mul (S₀ := S₀) (b := b) (d := d) (F := F)
    exact mul_right_cancel₀ (by positivity : (q : ℝ) ^ a ≠ 0) (by rw [h1, mul_assoc, hqa_eq])
  have hsum2 : ∑ ω : Ω, (crossEdgeCount ω : ℝ) ^ 2 ≤ (Fintype.card Ω : ℝ) * (μ + μ ^ 2) := by
    have h2 : (∑ ω : Ω, (crossEdgeCount ω : ℝ) ^ 2) * (q : ℝ) ^ (2 * a) ≤
        (Fintype.card Ω : ℝ) * ((q : ℝ) ^ (2 * b) * (q : ℝ) ^ a + (q : ℝ) ^ (4 * b)) := by
      exact_mod_cast sum_crossEdgeCount_sq_mul_le (S₀ := S₀) (b := b) hd (F := F)
    have hrhs : (q : ℝ) ^ (2 * b) * (q : ℝ) ^ a + (q : ℝ) ^ (4 * b) =
        (μ + μ ^ 2) * (q : ℝ) ^ (2 * a) := by
      rw [show (q : ℝ) ^ (4 * b) = ((q : ℝ) ^ (2 * b)) ^ 2 by rw [← pow_mul]; congr 1; omega,
        show (q : ℝ) ^ (2 * a) = ((q : ℝ) ^ a) ^ 2 by rw [← pow_mul, mul_comm], ← hqa_eq]; ring
    rw [hrhs, ← mul_assoc] at h2; exact le_of_mul_le_mul_right h2 (by positivity)
  have hvar : ∑ ω : Ω, ((crossEdgeCount ω : ℝ) - μ) ^ 2 ≤ (Fintype.card Ω : ℝ) * μ := by
    have hlin (ω : Ω) : ((crossEdgeCount ω : ℝ) - μ) ^ 2 =
        (crossEdgeCount ω : ℝ) ^ 2 - 2 * μ * (crossEdgeCount ω : ℝ) + μ ^ 2 := by ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum1]; nlinarith
  let Bad := Finset.univ.filter fun ω : Ω ↦ 2 * (crossEdgeCount ω : ℝ) < μ
  have hbad_sq : (#Bad : ℝ) * (μ ^ 2 / 4) ≤ (Fintype.card Ω : ℝ) * μ := by
    rw [show μ ^ 2 / 4 = (μ / 2) ^ 2 by ring]
    exact (by simp [nsmul_eq_mul] : (#Bad : ℝ) * (μ / 2) ^ 2 = ∑ _ω ∈ Bad, (μ / 2) ^ 2).trans_le <|
      (Finset.sum_le_sum fun ω hω ↦ by have := (Finset.mem_filter.mp hω).2; nlinarith).trans <|
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hvar
  have hq16 : (16 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hμ_ge : (16 : ℝ) ≤ μ := (by simpa using hq16 : (16 : ℝ) ≤ (q : ℝ) ^ 1).trans
    (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 2 * b - a))
  have h3 : 16 * (Fintype.card Ω : ℝ) * μ ≤ (Fintype.card Ω : ℝ) * μ ^ 2 := by
    rw [show 16 * (Fintype.card Ω : ℝ) * μ = (Fintype.card Ω : ℝ) * (16 * μ) by ring, sq]; gcongr
  exact Nat.cast_le.mp (by push_cast; exact le_of_mul_le_mul_right (by linarith :
    (4 : ℝ) * (#Bad : ℝ) * μ ^ 2 ≤ (Fintype.card Ω : ℝ) * μ ^ 2) (by positivity) :
    ((4 * #Bad : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ))

/-! ### Step 3: Extensions of a Root Map and Balancedness `p`-th Moment -/

private def extVertex {V : Type*} [DecidableEq V] {R : Finset V} {b : ℕ} {F : Type*}
    (φ : {v : V // v ∈ R} → (Fin b → F) ⊕ (Fin b → F))
    (τ : {v : V // v ∉ R} → Bool)
    (x : {v : V // v ∉ R} → (Fin b → F)) (v : V) : (Fin b → F) ⊕ (Fin b → F) :=
  if hv : v ∈ R then φ ⟨v, hv⟩ else cond (τ ⟨v, hv⟩) (.inr (x ⟨v, hv⟩)) (.inl (x ⟨v, hv⟩))

private noncomputable def extensionFinset {V : Type*} [Fintype V] [DecidableEq V]
    (H' : SimpleGraph V) [DecidableRel H'.Adj] (R : Finset V) {b d : ℕ} {F : Type*}
    [CommSemiring F] [Fintype F] [DecidableEq F]
    (φ : {v : V // v ∈ R} → (Fin b → F) ⊕ (Fin b → F))
    (τ : {v : V // v ∉ R} → Bool) (ω : {v : V // v ∉ R} → PolySpace b d F) :
    Finset ({v : V // v ∉ R} → (Fin b → F)) :=
  Finset.univ.filter fun x ↦
    Function.Injective (extVertex φ τ x) ∧
      ∀ u v : V, H'.Adj u v → (algBipGraph ω).Adj (extVertex φ τ x u) (extVertex φ τ x v)

private lemma rootedPower_free_of_card_extensionFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} [DecidableRel H'.Adj] {R : Finset V}
    (hS₀ : (Finset.univ \ R).Nonempty) {b d : ℕ} {F : Type*}
    [CommSemiring F] [Fintype F] [DecidableEq F]
    {ω : {v : V // v ∉ R} → PolySpace b d F} {B ℓ : ℕ}
    (hB : ∀ (φ : {v : V // v ∈ R} → (Fin b → F) ⊕ (Fin b → F))
      (τ : {v : V // v ∉ R} → Bool), #(extensionFinset H' R φ τ ω) ≤ B)
    (hℓ : 2 ^ #(Finset.univ \ R) * B < ℓ) :
    (H'.rootedPower R ℓ).Free (algBipGraph ω) := by
  classical
  rintro ⟨f⟩
  let φ : {v : V // v ∈ R} → (Fin b → F) ⊕ (Fin b → F) := fun u ↦ f (.inl u)
  let τSheet (i : Fin ℓ) (s : {v : V // v ∉ R}) : Bool := Sum.isRight (f (.inr (i, s)))
  let xSheet (i : Fin ℓ) (s : {v : V // v ∉ R}) : Fin b → F := Sum.elim id id (f (.inr (i, s)))
  have hrecon (i : Fin ℓ) (v : V) :
      extVertex φ (τSheet i) (xSheet i) v =
        if hv : v ∈ R then f (.inl ⟨v, hv⟩) else f (.inr (i, ⟨v, hv⟩)) := by
    by_cases hv : v ∈ R
    · simp [extVertex, hv, φ]
    · simp only [extVertex, hv, dite_false]
      rcases hf : f (.inr (i, ⟨v, hv⟩)) with x | y <;> simp [τSheet, xSheet, hf]
  have hmem (i : Fin ℓ) : xSheet i ∈ extensionFinset H' R φ (τSheet i) ω := by
    refine Finset.mem_filter.mpr ⟨mem_univ _, fun u v huv ↦ ?_, fun u v hadj ↦ ?_⟩
    · rw [hrecon i u, hrecon i v] at huv
      by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;>
        simp only [hu, hv, dite_true, dite_false] at huv <;>
        first | exact Subtype.ext_iff.mp (Sum.inl.inj (f.injective huv)) |
          exact (Sum.inl_ne_inr (f.injective huv)).elim |
          exact (Sum.inr_ne_inl (f.injective huv)).elim |
          exact Subtype.ext_iff.mp (Prod.ext_iff.mp (Sum.inr.inj (f.injective huv))).2
    · rw [hrecon i u, hrecon i v]
      by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, dite_true, dite_false] <;>
        exact f.toHom.map_adj (by
          first | exact rootedPower_adj_inl_inl.mpr hadj | exact rootedPower_adj_inl_inr.mpr hadj |
            exact rootedPower_adj_inr_inl.mpr hadj | exact rootedPower_adj_inr_inr.mpr ⟨rfl, hadj⟩)
  obtain ⟨v₀, hv₀⟩ := hS₀; have hv₀R : v₀ ∉ R := (Finset.mem_sdiff.mp hv₀).2
  let Total := (Finset.univ : Finset ({v : V // v ∉ R} → Bool)).sigma
    (fun τ ↦ extensionFinset H' R φ τ ω)
  have himg : ℓ ≤ #Total := by
    rw [← Finset.card_fin ℓ]
    refine Finset.card_le_card_of_injOn (fun i ↦ ⟨τSheet i, xSheet i⟩)
      (fun i _ ↦ Finset.mem_sigma.mpr ⟨mem_univ _, hmem i⟩) (fun i _ j _ hij ↦ ?_)
    have hτ : τSheet i = τSheet j := (Sigma.ext_iff.mp hij).1
    have hx : xSheet i = xSheet j := eq_of_heq (Sigma.ext_iff.mp hij).2
    have hext : extVertex φ (τSheet i) (xSheet i) v₀ = extVertex φ (τSheet j) (xSheet j) v₀ := by
      rw [hτ, hx]
    rw [hrecon i v₀, hrecon j v₀, dite_eq_right hv₀R, dite_eq_right hv₀R] at hext
    exact (Prod.ext_iff.mp (Sum.inr.inj (f.injective hext))).1
  have htot_le : #Total ≤ 2 ^ #(Finset.univ \ R) * B := by
    rw [Finset.card_sigma]; refine (Finset.sum_le_sum fun τ _ ↦ hB φ τ).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
      card_subtype_notMem]
  omega

private def crossPair {b : ℕ} {F : Type*} [Zero F] :
    Sym2 ((Fin b → F) ⊕ (Fin b → F)) → (Fin b → F) × (Fin b → F) :=
  Sym2.lift ⟨fun z₁ z₂ ↦ match z₁, z₂ with
    | .inl x, .inr y => (x, y) | .inr y, .inl x => (x, y) | _, _ => (0, 0),
    fun z₁ z₂ ↦ by cases z₁ <;> cases z₂ <;> rfl⟩

private lemma crossPair_spec {S₀ : Type*} {b d : ℕ} {F : Type*} [CommSemiring F]
    {ω₀ : S₀ → PolySpace b d F} {z₁ z₂ : (Fin b → F) ⊕ (Fin b → F)}
    (h0 : (algBipGraph ω₀).Adj z₁ z₂) :
    s(.inl (crossPair s(z₁, z₂)).1, .inr (crossPair s(z₁, z₂)).2) = s(z₁, z₂) ∧
      ∀ ω : S₀ → PolySpace b d F,
        (algBipGraph ω).Adj (.inl (crossPair s(z₁, z₂)).1) (.inr (crossPair s(z₁, z₂)).2) ↔
          (algBipGraph ω).Adj z₁ z₂ := by
  cases z₁ <;> cases z₂ <;>
    first | cases h0 | exact ⟨rfl, fun _ ↦ Iff.rfl⟩ | exact ⟨Sym2.eq_swap, fun _ ↦ Iff.rfl⟩

private lemma card_valid_omega_mul_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} [DecidableRel H'.Adj] {R : Finset V}
    (hbal : H'.IsBalancedRooted R) {b d p : ℕ}
    (hb : b = #(H'.incidentEdgeFinset (Finset.univ \ R))) (hpb : p * b ≤ d + 1)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (φ : {v : V // v ∈ R} → (Fin b → F) ⊕ (Fin b → F)) (τ : {v : V // v ∉ R} → Bool)
    (xs : Fin p → {v : V // v ∉ R} → (Fin b → F)) (A : Fin p → Finset V)
    (hA_sub : ∀ t : Fin p, A t ⊆ Finset.univ \ R)
    (hA_fresh : ∀ {t j : Fin p}, j < t → ∀ {v : V}, v ∈ A t → ∀ w : V,
      extVertex φ τ (xs t) v ≠ extVertex φ τ (xs j) w) :
    #(Finset.univ.filter fun ω : {v : V // v ∉ R} → PolySpace b d F ↦
        ∀ t : Fin p, xs t ∈ extensionFinset H' R φ τ ω) *
      ((Fintype.card F) ^ b) ^ (∑ t : Fin p, #(A t)) ≤
      Fintype.card ({v : V // v ∉ R} → PolySpace b d F) := by
  classical
  let S₀ := {v : V // v ∉ R}; let Ω := S₀ → PolySpace b d F; set a := #(Finset.univ \ R)
  by_cases hex : ∃ ω₀ : Ω, ∀ t : Fin p, xs t ∈ extensionFinset H' R φ τ ω₀
  · obtain ⟨ω₀, hω₀⟩ := hex
    let ψ (t : Fin p) := extVertex φ τ (xs t)
    have hψ_inj (t : Fin p) : Function.Injective (ψ t) := (Finset.mem_filter.mp (hω₀ t)).2.1
    have hψ_adj (t : Fin p) {u v : V} (h : H'.Adj u v) : (algBipGraph ω₀).Adj (ψ t u) (ψ t v) :=
      (Finset.mem_filter.mp (hω₀ t)).2.2 u v h
    let edgeMap (t : Fin p) (e : Sym2 V) : (Fin b → F) × (Fin b → F) := crossPair (e.map (ψ t))
    have hedgeMap_eq (t : Fin p) {e : Sym2 V} (he : e ∈ H'.edgeFinset) :
        s(.inl (edgeMap t e).1, .inr (edgeMap t e).2) = e.map (ψ t) := by
      induction e using Sym2.ind with | _ u v =>
      exact (crossPair_spec (hψ_adj t (mem_edgeFinset.mp he))).1
    let stepEdges (t : Fin p) := (H'.incidentEdgeFinset (Finset.univ \ R)).image (edgeMap t)
    let Eset := (Finset.univ : Finset (Fin p)).biUnion stepEdges; set m := #Eset
    have hm_le : m ≤ p * b := Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun t _ ↦ Finset.card_image_le.trans_eq hb.symm).trans_eq (by simp)
    let newEdgesAt (t : Fin p) := (H'.incidentEdgeFinset (A t)).image (edgeMap t)
    have hnew_card (t : Fin p) : #(H'.incidentEdgeFinset (A t)) = #(newEdgesAt t) :=
      (Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ Sym2.map.injective (hψ_inj t) <| by
        rw [← hedgeMap_eq t (mem_incidentEdgeFinset.mp he₁).1,
          ← hedgeMap_eq t (mem_incidentEdgeFinset.mp he₂).1, heq]).symm
    have hnew_disj : Pairwise fun t₁ t₂ : Fin p ↦ Disjoint (newEdgesAt t₁) (newEdgesAt t₂) := by
      intro t₁ t₂ hne
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      refine Finset.disjoint_left.mpr fun xy h₁ h₂ ↦ ?_
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨e₂, he₂, hxy₂⟩ := Finset.mem_image.mp h₂
      have hsym_eq : e₂.map (ψ t₂) = e₁.map (ψ t₁) := by
        rw [← hedgeMap_eq t₂ (mem_incidentEdgeFinset.mp he₂).1,
          ← hedgeMap_eq t₁ (mem_incidentEdgeFinset.mp he₁).1, hxy₂]
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      obtain ⟨_, w, hwA, hwe₂⟩ := mem_incidentEdgeFinset.mp he₂
      rcases Sym2.mem_iff.mp hwe₂ with rfl | rfl <;>
        rcases Sym2.eq_iff.mp hsym_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
        first | exact hA_fresh hlt hwA u₁ hA | exact hA_fresh hlt hwA v₁ hA |
          exact hA_fresh hlt hwA v₁ hB | exact hA_fresh hlt hwA u₁ hB
    have hm_sum_ge : ∑ t : Fin p, #(H'.incidentEdgeFinset (A t)) ≤ m :=
      (Finset.sum_congr rfl fun t _ ↦ hnew_card t).trans_le <|
        (Finset.card_biUnion fun _ _ _ _ hne ↦ hnew_disj hne).symm.trans_le <|
          Finset.card_le_card fun _ hxy ↦ by
            obtain ⟨t, ht, hmem⟩ := Finset.mem_biUnion.mp hxy
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
            exact Finset.mem_biUnion.mpr ⟨t, ht,
              Finset.mem_image.mpr ⟨e, H'.incidentEdgeFinset_mono (hA_sub t) he, rfl⟩⟩
    have hbm_le_am : b * ∑ t : Fin p, #(A t) ≤ a * m := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun t _ ↦
          hb ▸ (isBalancedRooted_iff_mul_le.mp hbal).2.2 (A t) (hA_sub t)).trans ?_
      rw [Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left a hm_sum_ge
    let pts : Fin m → (Fin b → F) × (Fin b → F) := fun i ↦ (Eset.equivFin.symm i).val
    have hsub_omega : (Finset.univ.filter fun ω : Ω ↦
        ∀ t : Fin p, xs t ∈ extensionFinset H' R φ τ ω) ⊆
        Finset.univ.filter fun ω : Ω ↦
          ∀ i : Fin m, (algBipGraph ω).Adj (.inl (pts i).1) (.inr (pts i).2) := fun ω hω ↦ by
      refine Finset.mem_filter.mpr ⟨mem_univ ω, fun i ↦ ?_⟩
      obtain ⟨t, -, hstep⟩ := Finset.mem_biUnion.mp (Eset.equivFin.symm i).property
      obtain ⟨e, he, hpt_eq⟩ := Finset.mem_image.mp hstep
      rw [show pts i = edgeMap t e from hpt_eq.symm]
      induction e using Sym2.ind with | _ u v =>
      have hadj := mem_edgeFinset.mp (mem_incidentEdgeFinset.mp he).1
      exact (crossPair_spec (hψ_adj t hadj)).2 ω |>.mpr
        ((Finset.mem_filter.mp ((Finset.mem_filter.mp hω).2 t)).2.2 u v hadj)
    have hfib := card_filter_algBipGraph_adj_mul (S₀ := S₀) (b := b) (d := d) (F := F) (r := m)
      (hm_le.trans hpb) (Subtype.val_injective.comp Eset.equivFin.symm.injective)
    rw [card_subtype_notMem, ← pow_mul] at *
    exact (Nat.mul_le_mul (Finset.card_le_card hsub_omega)
      (Nat.pow_le_pow_right Fintype.card_pos hbm_le_am)).trans_eq hfib
  · push Not at hex
    rw [show (Finset.univ.filter fun ω : Ω ↦ ∀ t : Fin p, xs t ∈ extensionFinset H' R φ τ ω) = ∅ by
      ext ω; simp only [Finset.mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hall; obtain ⟨t, ht⟩ := hex ω; exact ht (hall t), Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- First-occurrence profile bound: for nonempty `Z`, if `f x * |Z| ^ #(fresh x) ≤ M` for all
`x : α → Z`, then `∑ x, f x ≤ N ^ N * M`. -/
private lemma sum_over_profiles_le {α β Y Z : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [Fintype Z] [DecidableEq Y] (hZ : 0 < Fintype.card Z) {N M : ℕ} (eIdx : β ⊕ α ≃ Fin N)
    (φ : β → Y) (emb : α → Z → Y) (hemb : ∀ a : α, Function.Injective (emb a))
    (f : (α → Z) → ℕ)
    (hf : ∀ x : α → Z,
      f x * (Fintype.card Z) ^
        #(Finset.univ.filter fun a : α ↦
          (∀ b : β, eIdx (.inl b) < eIdx (.inr a) → emb a (x a) ≠ φ b) ∧
          (∀ a' : α, eIdx (.inr a') < eIdx (.inr a) → emb a (x a) ≠ emb a' (x a'))) ≤ M) :
    ∑ x : α → Z, f x ≤ N ^ N * M := by
  classical
  let valOf (x : α → Z) (i : Fin N) : Y :=
    match eIdx.symm i with | .inl b => φ b | .inr a => emb a (x a)
  let eqSet (x : α → Z) (i : Fin N) := Finset.univ.filter fun j : Fin N ↦ valOf x j = valOf x i
  let profile (x : α → Z) (i : Fin N) : Fin N :=
    (eqSet x i).min' ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  have hprofile_le (x : α → Z) (i : Fin N) : profile x i ≤ i :=
    Finset.min'_le (eqSet x i) i (Finset.mem_filter.mpr ⟨mem_univ i, rfl⟩)
  have hvalOf_profile (x : α → Z) (i : Fin N) : valOf x (profile x i) = valOf x i :=
    (Finset.mem_filter.mp (Finset.min'_mem (eqSet x i) _)).2
  let NewAlpha (π : Fin N → Fin N) : Finset α :=
    Finset.univ.filter fun a : α ↦ π (eIdx (.inr a)) = eIdx (.inr a)
  have hcard_profile (π : Fin N → Fin N) :
      #(Finset.univ.filter fun x : α → Z ↦ profile x = π) ≤ (Fintype.card Z) ^ #(NewAlpha π) := by
    let res (x : α → Z) (a : NewAlpha π) : Z := x a.val
    refine (Finset.card_le_card_of_injOn res (fun _ _ ↦ mem_univ _) ?_).trans_eq
      (by simp [Fintype.card_pi])
    intro x₁ hx₁ x₂ hx₂ hres
    have hx₁' : profile x₁ = π := (Finset.mem_filter.mp hx₁).2
    have hx₂' : profile x₂ = π := (Finset.mem_filter.mp hx₂).2
    have hval_eq (n : ℕ) : ∀ i : Fin N, i.val = n → valOf x₁ i = valOf x₂ i := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hi
        rcases eq_or_lt_of_le (hprofile_le x₁ i) with hmin | hlt
        · have hπi : π i = i := (congrFun hx₁'.symm i).trans hmin
          rcases hsym : eIdx.symm i with b | a
          · simp [valOf, hsym]
          · have ha_mem : a ∈ NewAlpha π :=
              Finset.mem_filter.mpr ⟨mem_univ a, by rwa [← hsym, eIdx.apply_symm_apply]⟩
            have hza : x₁ a = x₂ a := congrFun hres ⟨a, ha_mem⟩
            simp [valOf, hsym, hza]
        · rw [show valOf x₁ i = valOf x₁ (π i) by rw [← congrFun hx₁' i, hvalOf_profile],
            show valOf x₂ i = valOf x₂ (π i) by rw [← congrFun hx₂' i, hvalOf_profile]]
          exact ih (π i).val (by rw [← congrFun hx₁' i, ← hi]; exact hlt) (π i) rfl
    funext a; have hv := hval_eq (eIdx (.inr a)).val (eIdx (.inr a)) rfl
    simp only [valOf, Equiv.symm_apply_apply] at hv; exact hemb a hv
  have hNewAlpha_eq (x : α → Z) :
      NewAlpha (profile x) = Finset.univ.filter fun a : α ↦
        (∀ b : β, eIdx (.inl b) < eIdx (.inr a) → emb a (x a) ≠ φ b) ∧
        (∀ a' : α, eIdx (.inr a') < eIdx (.inr a) → emb a (x a) ≠ emb a' (x a')) := by
    ext a; simp only [NewAlpha, Finset.mem_filter, mem_univ, true_and]
    refine ⟨fun hmin ↦ ⟨fun b hlt heq ↦ ?_, fun a' hlt heq ↦ ?_⟩, fun ⟨hb_ne, ha_ne⟩ ↦ ?_⟩
    · exact not_lt_of_ge (hmin ▸ Finset.min'_le (eqSet x _) (eIdx (.inl b))
        (Finset.mem_filter.mpr ⟨mem_univ _, by simp [valOf, heq.symm]⟩)) hlt
    · exact not_lt_of_ge (hmin ▸ Finset.min'_le (eqSet x _) (eIdx (.inr a'))
        (Finset.mem_filter.mpr ⟨mem_univ _, by simp [valOf, heq.symm]⟩)) hlt
    · refine le_antisymm (hprofile_le x (eIdx (.inr a))) ?_
      by_contra! hlt; have hval := hvalOf_profile x (eIdx (.inr a))
      rcases hsym : eIdx.symm (profile x (eIdx (.inr a))) with b | a'
      · have hij := (congrArg eIdx hsym.symm).trans (eIdx.apply_symm_apply _)
        rw [← hij] at hlt hval; simp only [valOf, Equiv.symm_apply_apply] at hval
        exact hb_ne b hlt hval.symm
      · have hij := (congrArg eIdx hsym.symm).trans (eIdx.apply_symm_apply _)
        rw [← hij] at hlt hval; simp only [valOf, Equiv.symm_apply_apply] at hval
        exact ha_ne a' hlt hval.symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := profile) (f := f) (fun _ _ ↦ mem_univ _)]
  have h1 (π : Fin N → Fin N) : ∑ x ∈ Finset.univ.filter (fun x ↦ profile x = π), f x ≤ M := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hZ #(NewAlpha π)); rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun x hx ↦ by
        rw [← (Finset.mem_filter.mp hx).2, hNewAlpha_eq x]; exact hf x).trans <|
      (by simp : ∑ _x ∈ Finset.univ.filter (fun x ↦ profile x = π), M =
        #(Finset.univ.filter fun x ↦ profile x = π) * M).trans_le <|
        (Nat.mul_le_mul_right M (hcard_profile π)).trans_eq (Nat.mul_comm _ _)
  exact (Finset.sum_le_sum fun π _ ↦ h1 π).trans_eq (by simp [Fintype.card_pi])

/-- Balancedness `p`-th moment bound for `extensionFinset`. -/
private lemma sum_card_extensionFinset_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} [DecidableRel H'.Adj] {R : Finset V}
    (hbal : H'.IsBalancedRooted R) {b d p : ℕ}
    (hb : b = #(H'.incidentEdgeFinset (Finset.univ \ R))) (hpb : p * b ≤ d + 1)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (φ : {v : V // v ∈ R} → (Fin b → F) ⊕ (Fin b → F)) (τ : {v : V // v ∉ R} → Bool) :
    ∑ ω : {v : V // v ∉ R} → PolySpace b d F, #(extensionFinset H' R φ τ ω) ^ p ≤
      (#R + p * #(Finset.univ \ R)) ^ (#R + p * #(Finset.univ \ R)) *
        Fintype.card ({v : V // v ∉ R} → PolySpace b d F) := by
  classical
  let S₀ := {v : V // v ∉ R}; let R₀ := {v : V // v ∈ R}; let Ω := S₀ → PolySpace b d F
  set a := #(Finset.univ \ R); set N := #R + p * a
  let eR : R₀ ≃ Fin #R :=
    (Fintype.equivFin R₀).trans (Equiv.cast (congrArg Fin (Fintype.card_coe R)))
  let eS : S₀ ≃ Fin a :=
    (Fintype.equivFin S₀).trans (Equiv.cast (congrArg Fin (card_subtype_notMem R)))
  let eIdx : R₀ ⊕ (Fin p × S₀) ≃ Fin N :=
    (Equiv.sumCongr eR ((Equiv.prodCongr (Equiv.refl (Fin p)) eS).trans finProdFinEquiv)).trans
      finSumFinEquiv
  have heIdx_inl_lt_inr (r : R₀) (t : Fin p) (s : S₀) : eIdx (.inl r) < eIdx (.inr (t, s)) := by
    change finSumFinEquiv (.inl (eR r)) < finSumFinEquiv (.inr (finProdFinEquiv (t, eS s)))
    rw [Fin.lt_def, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd]; exact Nat.lt_of_lt_of_le (eR r).isLt (Nat.le_add_right _ _)
  have heIdx_inr_lt_inr {t₁ t₂ : Fin p} (ht : t₁ < t₂) (s₁ s₂ : S₀) :
      eIdx (.inr (t₁, s₁)) < eIdx (.inr (t₂, s₂)) := by
    change finSumFinEquiv (.inr (finProdFinEquiv (t₁, eS s₁))) <
      finSumFinEquiv (.inr (finProdFinEquiv (t₂, eS s₂)))
    rw [Fin.lt_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.val_natAdd,
      Fin.val_natAdd]
    change #R + ((eS s₁).val + a * t₁.val) < #R + ((eS s₂).val + a * t₂.val)
    have := (eS s₁).isLt; have hmul : a * (t₁.val + 1) ≤ a * t₂.val := Nat.mul_le_mul_left a ht
    rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  let emb (ts : Fin p × S₀) (z : Fin b → F) : (Fin b → F) ⊕ (Fin b → F) :=
    cond (τ ts.2) (.inr z) (.inl z)
  have hemb (ts : Fin p × S₀) : Function.Injective (emb ts) := fun _ _ hz ↦ by
    dsimp only [emb] at hz; cases hτ : τ ts.2 <;> rw [hτ] at hz <;>
      first | exact Sum.inl.inj hz | exact Sum.inr.inj hz
  let fCount (x : Fin p × S₀ → (Fin b → F)) : ℕ :=
    #(Finset.univ.filter fun ω : Ω ↦ ∀ t : Fin p, (fun s ↦ x (t, s)) ∈ extensionFinset H' R φ τ ω)
  have hsum_eq : ∑ ω : Ω, #(extensionFinset H' R φ τ ω) ^ p =
      ∑ x : Fin p × S₀ → (Fin b → F), fCount x := by
    have h1 (ω : Ω) : #(extensionFinset H' R φ τ ω) ^ p =
        ∑ x : Fin p × S₀ → (Fin b → F),
          if ∀ t : Fin p, (fun s ↦ x (t, s)) ∈ extensionFinset H' R φ τ ω then 1 else 0 := by
      rw [← Finset.card_filter, ← Fintype.card_piFinset_const]
      exact Finset.card_bij (fun xs _ ts ↦ xs ts.1 ts.2)
        (fun xs hxs ↦ Finset.mem_filter.mpr ⟨mem_univ _, Fintype.mem_piFinset.mp hxs⟩)
        (fun _ _ _ _ h ↦ funext fun t ↦ funext fun s ↦ congrFun h (t, s))
        (fun x hx ↦ ⟨fun t s ↦ x (t, s), Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hx).2, rfl⟩)
    simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  rw [hsum_eq]
  refine sum_over_profiles_le (by simp [Fintype.card_pos]) eIdx φ emb hemb fCount fun x ↦ ?_
  let xs (t : Fin p) (s : S₀) := x (t, s)
  let Fresh : Finset (Fin p × S₀) := Finset.univ.filter fun ts : Fin p × S₀ ↦
    (∀ r : R₀, eIdx (.inl r) < eIdx (.inr ts) → emb ts (x ts) ≠ φ r) ∧
    (∀ ts' : Fin p × S₀, eIdx (.inr ts') < eIdx (.inr ts) → emb ts (x ts) ≠ emb ts' (x ts'))
  let A (t : Fin p) : Finset V :=
    (Finset.univ.filter fun s : S₀ ↦ (t, s) ∈ Fresh).map ⟨Subtype.val, Subtype.val_injective⟩
  have hA_sub (t : Fin p) : A t ⊆ Finset.univ \ R := fun _ hv ↦ by
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hv; exact Finset.mem_sdiff.mpr ⟨mem_univ _, s.property⟩
  have hcard_eq : #Fresh = ∑ t : Fin p, #(A t) := by
    simp_rw [show ∀ t, #(A t) = #(Finset.univ.filter fun s : S₀ ↦ (t, s) ∈ Fresh) from
      fun _ ↦ Finset.card_map _, ← Finset.card_sigma]
    exact Finset.card_bij (fun ts _ ↦ ⟨ts.1, ts.2⟩)
      (fun ts hts ↦ Finset.mem_sigma.mpr ⟨mem_univ _, Finset.mem_filter.mpr ⟨mem_univ _, hts⟩⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Sigma.ext_iff.mp h).1 (eq_of_heq (Sigma.ext_iff.mp h).2))
      (fun ⟨t, s⟩ h ↦ ⟨(t, s), (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2, rfl⟩)
  rw [show Fintype.card (Fin b → F) = (Fintype.card F) ^ b by simp, hcard_eq]
  refine card_valid_omega_mul_pow_le hbal hb hpb φ τ xs A hA_sub fun {t j} hj {v} hv w heq ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨hroot, hearlier⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
  change extVertex φ τ (xs t) s.val = extVertex φ τ (xs j) w at heq
  simp only [extVertex, s.property, dite_false] at heq
  by_cases hwR : w ∈ R
  · simp only [hwR, dite_true] at heq; exact hroot ⟨w, hwR⟩ (heIdx_inl_lt_inr ⟨w, hwR⟩ t s) heq
  · simp only [hwR, dite_false] at heq
    exact hearlier (j, ⟨w, hwR⟩) (heIdx_inr_lt_inr hj ⟨w, hwR⟩ s) heq

/-! ### Step 4: Polynomial Representation and `extensionFinset` Dichotomy -/

private lemma totalDegree_aeval_le_of_le_one {σ τ R : Type*} [CommRing R]
    (f : σ → MvPolynomial τ R) (hf : ∀ i : σ, (f i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun μ hμ ↦
    (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left (μ i) (hf i)).trans (Nat.mul_one (μ i)).le)).trans
      (MvPolynomial.le_totalDegree hμ)

/-- Uniform bounded-or-linear dichotomy for `#(extensionFinset H' R φ τ ω)` via Rabinowitsch and
`MvPolynomial.exists_affineCommonZeroCard_le_or_ge_div`. -/
private lemma exists_extensionFinset_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (H' : SimpleGraph V) [DecidableRel H'.Adj] (R : Finset V) (b d : ℕ) (hb1 : 1 ≤ b) :
    ∃ (B₀ C₀ : ℕ), 1 ≤ B₀ ∧ 1 ≤ C₀ ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (φ : {v : V // v ∈ R} → (Fin b → F) ⊕ (Fin b → F))
        (τ : {v : V // v ∉ R} → Bool) (ω : {v : V // v ∉ R} → PolySpace b d F),
        #(extensionFinset H' R φ τ ω) ≤ B₀ ∨
          Fintype.card F ≤ C₀ * #(extensionFinset H' R φ τ ω) := by
  classical
  let S₀ := {v : V // v ∉ R}
  let Pairs := {uv : V × V // uv.1 ≠ uv.2 ∧ (uv.1 ∉ R ∨ uv.2 ∉ R)}
  let EdgeType := {uv : V × V // H'.Adj uv.1 uv.2}
  set mVar := Fintype.card (Option (S₀ × Fin b)); set rEq := Fintype.card (Option (EdgeType × S₀))
  set dMax := max d (1 + Fintype.card Pairs)
  obtain ⟨C₀, hC₀1, hDich⟩ :=
    MvPolynomial.exists_affineCommonZeroCard_le_or_ge_div.{0} mVar rEq dMax
  refine ⟨b ^ Fintype.card Pairs * C₀, C₀, Nat.mul_pos (pow_pos hb1 _) hC₀1, hC₀1,
    fun F _ _ _ φ τ ω ↦ ?_⟩
  let sideOf (v : V) : Bool := if hv : v ∈ R then Sum.isRight (φ ⟨v, hv⟩) else τ ⟨v, hv⟩
  let valRoot (v : V) (hv : v ∈ R) : Fin b → F := Sum.elim id id (φ ⟨v, hv⟩)
  let vVec (x : S₀ → Fin b → F) (v : V) : Fin b → F :=
    if hv : v ∈ R then valRoot v hv else x ⟨v, hv⟩
  have hext_eq (x : S₀ → Fin b → F) (v : V) :
      extVertex φ τ x v = cond (sideOf v) (.inr (vVec x v)) (.inl (vVec x v)) := by
    by_cases hv : v ∈ R
    · simp only [extVertex, sideOf, vVec, valRoot, hv, dite_true]; cases φ ⟨v, hv⟩ <;> rfl
    · simp only [extVertex, sideOf, vVec, hv, dite_false]
  by_cases hcompat : Function.Injective φ ∧ ∀ u v : V, H'.Adj u v → sideOf u ≠ sideOf v
  · obtain ⟨hφ_inj, hside_adj⟩ := hcompat
    let PairsSame :=
      {uv : V × V // uv.1 ≠ uv.2 ∧ (uv.1 ∉ R ∨ uv.2 ∉ R) ∧ sideOf uv.1 = sideOf uv.2}
    have hcard_PairsSame : Fintype.card PairsSame ≤ Fintype.card Pairs :=
      Fintype.card_le_of_injective (fun π : PairsSame ↦
          (⟨π.val, π.property.1, π.property.2.1⟩ : Pairs))
        (fun _ _ h ↦ Subtype.ext (congrArg (fun p : Pairs ↦ p.val) h))
    let eVar : Option (S₀ × Fin b) ≃ Fin mVar := Fintype.equivFin _
    let eEq : Option (EdgeType × S₀) ≃ Fin rEq := Fintype.equivFin _
    let coordPoly (v : V) (c : Fin b) : MvPolynomial (Fin mVar) F :=
      if hv : v ∈ R then MvPolynomial.C (valRoot v hv c)
      else MvPolynomial.X (eVar (some (⟨v, hv⟩, c)))
    have hcoord_deg (v : V) (c : Fin b) : (coordPoly v c).totalDegree ≤ 1 := by
      dsimp only [coordPoly]; split_ifs <;> simp [totalDegree_C, totalDegree_X]
    let mkPt (x : S₀ → Fin b → F) (z : F) (i : Fin mVar) : F :=
      match eVar.symm i with | none => z | some (s, c) => x s c
    let subFinset (γ : PairsSame → Fin b) := (extensionFinset H' R φ τ ω).filter fun x ↦
      ∀ π : PairsSame, vVec x π.val.1 (γ π) ≠ vVec x π.val.2 (γ π)
    have hcover : extensionFinset H' R φ τ ω ⊆
        (Finset.univ : Finset (PairsSame → Fin b)).biUnion subFinset := fun x hx ↦ by
      have hex_c (π : PairsSame) : ∃ c : Fin b, vVec x π.val.1 c ≠ vVec x π.val.2 c := by
        by_contra! hall
        exact π.property.1 ((Finset.mem_filter.mp hx).2.1
          (by rw [hext_eq x π.val.1, hext_eq x π.val.2, π.property.2.2, funext hall]))
      exact Finset.mem_biUnion.mpr ⟨fun π ↦ (hex_c π).choose, mem_univ _,
        Finset.mem_filter.mpr ⟨hx, fun π ↦ (hex_c π).choose_spec⟩⟩
    let leftEnd (e : EdgeType) : V := cond (sideOf e.val.1) e.val.2 e.val.1
    let rightEnd (e : EdgeType) : V := cond (sideOf e.val.1) e.val.1 e.val.2
    let edgeSubst (e : EdgeType) : Fin b ⊕ Fin b → MvPolynomial (Fin mVar) F :=
      Sum.elim (coordPoly (leftEnd e)) (coordPoly (rightEnd e))
    have hsub_dich (γ : PairsSame → Fin b) :
        #(subFinset γ) ≤ C₀ ∨ Fintype.card F ≤ C₀ * #(subFinset γ) := by
      let rabPoly : MvPolynomial (Fin mVar) F :=
        MvPolynomial.X (eVar none) *
          (∏ π : PairsSame, (coordPoly π.val.1 (γ π) - coordPoly π.val.2 (γ π))) - 1
      let Pγ (j : Fin rEq) : MvPolynomial (Fin mVar) F :=
        match eEq.symm j with
        | none => rabPoly
        | some (e, s) => MvPolynomial.aeval (edgeSubst e) (ω s).val
      have hPγ_deg (j : Fin rEq) : (Pγ j).totalDegree ≤ dMax := by
        dsimp only [Pγ]; cases eEq.symm j with
        | none =>
          have h1 : rabPoly.totalDegree ≤ 1 + Fintype.card PairsSame := by
            dsimp only [rabPoly]; rw [sub_eq_add_neg]
            refine (totalDegree_add _ _).trans
              (max_le ?_ (by simp [totalDegree_neg, totalDegree_one]))
            refine (totalDegree_mul _ _).trans (Nat.add_le_add (by simp [totalDegree_X]) ?_)
            refine (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun π _ ↦ (?_ : _ ≤ 1)).trans_eq (by simp))
            rw [sub_eq_add_neg]; exact (totalDegree_add _ _).trans
              (max_le (hcoord_deg _ _) (by rw [totalDegree_neg]; exact hcoord_deg _ _))
          exact h1.trans ((Nat.add_le_add_left hcard_PairsSame 1).trans (le_max_right _ _))
        | some es =>
          exact (totalDegree_aeval_le_of_le_one _ (fun bc ↦ by cases bc <;> exact hcoord_deg _ _)
            _).trans (((mem_restrictTotalDegree _ _ _).mp (ω es.2).property).trans
                (le_max_left _ _))
      have hcard_eq : #(subFinset γ) = MvPolynomial.affineCommonZeroCard F Pγ := by
        rw [MvPolynomial.affineCommonZeroCard_eq_card_finset]
        let prodVal (x : S₀ → Fin b → F) : F :=
          ∏ π : PairsSame, (vVec x π.val.1 (γ π) - vVec x π.val.2 (γ π))
        have hcoord_y (y : Fin mVar → F) (v : V) (c : Fin b) :
            MvPolynomial.eval y (coordPoly v c) =
              vVec (fun s c' ↦ y (eVar (some (s, c')))) v c := by
          dsimp only [coordPoly, vVec]; split_ifs <;> simp
        have heval_rab (y : Fin mVar → F) : MvPolynomial.eval y rabPoly =
            y (eVar none) * prodVal (fun s c ↦ y (eVar (some (s, c)))) - 1 := by
          simp [rabPoly, prodVal, map_prod, hcoord_y]
        have heval_edge (y : Fin mVar → F) (e : EdgeType) (s : S₀) :
            MvPolynomial.eval y (MvPolynomial.aeval (edgeSubst e) (ω s).val) =
              let x : S₀ → Fin b → F := fun s' c ↦ y (eVar (some (s', c)))
              MvPolynomial.eval (Sum.elim (vVec x (leftEnd e)) (vVec x (rightEnd e)))
                  (ω s).val := by
          change MvPolynomial.aeval y (MvPolynomial.aeval (edgeSubst e) (ω s).val) = _
          rw [MvPolynomial.comp_aeval_apply]
          change MvPolynomial.eval (fun bc ↦ MvPolynomial.eval y (edgeSubst e bc)) (ω s).val = _
          rw [show (fun bc ↦ MvPolynomial.eval y (edgeSubst e bc)) =
            Sum.elim (vVec (fun s' c ↦ y (eVar (some (s', c)))) (leftEnd e))
              (vVec (fun s' c ↦ y (eVar (some (s', c)))) (rightEnd e)) by
            ext bc; cases bc <;> simp [edgeSubst, hcoord_y]]
        have hadj_iff_eval (x : S₀ → Fin b → F) (e : EdgeType) :
            (algBipGraph ω).Adj (extVertex φ τ x e.val.1) (extVertex φ τ x e.val.2) ↔
              ∀ s : S₀, MvPolynomial.eval (Sum.elim (vVec x (leftEnd e)) (vVec x (rightEnd e)))
                (ω s).val = 0 := by
          have hne_side := hside_adj e.val.1 e.val.2 e.property
          rw [hext_eq x e.val.1, hext_eq x e.val.2]; dsimp only [leftEnd, rightEnd]
          cases hs1 : sideOf e.val.1 <;> cases hs2 : sideOf e.val.2 <;>
            first | rfl | exact False.elim (hne_side (hs1.trans hs2.symm))
        refine Finset.card_bij (fun x _ ↦ mkPt x (prodVal x)⁻¹)
          (fun x hx ↦ ?_) (fun _ _ _ _ heq ↦ funext fun s ↦ funext fun c ↦ by
            simpa [mkPt] using congrFun heq (eVar (some (s, c)))) (fun y hy ↦ ?_)
        · obtain ⟨hx_ext, hx_sep⟩ := Finset.mem_filter.mp hx
          have heta : (fun s c ↦ mkPt x (prodVal x)⁻¹ (eVar (some (s, c)))) = x := by
            ext s c; simp [mkPt]
          rw [MvPolynomial.mem_affineCommonZeroFinset_iff F]; intro j; dsimp only [Pγ]
          cases eEq.symm j with
          | none =>
            rw [heval_rab, show mkPt x (prodVal x)⁻¹ (eVar none) = (prodVal x)⁻¹ by simp [mkPt],
              heta, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun π _ ↦
                sub_ne_zero.mpr (hx_sep π)), sub_self]
          | some es =>
            rw [heval_edge]; dsimp only; rw [heta]
            exact (hadj_iff_eval x es.1).mp
              ((Finset.mem_filter.mp hx_ext).2.2 es.1.val.1 es.1.val.2 es.1.property) es.2
        · have hy0 := (MvPolynomial.mem_affineCommonZeroFinset_iff F).mp hy
          let x : S₀ → Fin b → F := fun s c ↦ y (eVar (some (s, c)))
          have hrab0 := hy0 (eEq none)
          simp only [Pγ, Equiv.symm_apply_apply, heval_rab] at hrab0
          have hmul1 : y (eVar none) * prodVal x = 1 := sub_eq_zero.mp hrab0
          have hx_sep (π : PairsSame) : vVec x π.val.1 (γ π) ≠ vVec x π.val.2 (γ π) := fun h0 ↦
            right_ne_zero_of_mul_eq_one hmul1
              (Finset.prod_eq_zero (mem_univ π) (sub_eq_zero.mpr h0))
          have hx_adj (u v : V) (huv : H'.Adj u v) :
              (algBipGraph ω).Adj (extVertex φ τ x u) (extVertex φ τ x v) :=
            (hadj_iff_eval x ⟨(u, v), huv⟩).mpr fun s ↦ by
              simpa only [Pγ, Equiv.symm_apply_apply, heval_edge] using
                hy0 (eEq (some (⟨(u, v), huv⟩, s)))
          have hx_inj : Function.Injective (extVertex φ τ x) := fun u w huw ↦ by
            by_contra hne
            by_cases hbothR : u ∈ R ∧ w ∈ R
            · simp only [extVertex, hbothR.1, hbothR.2, dite_true] at huw
              exact hne (Subtype.ext_iff.mp (hφ_inj huw))
            · rw [hext_eq x u, hext_eq x w] at huw
              cases hs1 : sideOf u <;> cases hs2 : sideOf w <;> rw [hs1, hs2] at huw <;>
                first | cases huw |
                  exact hx_sep ⟨(u, w), hne, by tauto, hs1.trans hs2.symm⟩
                    (congrFun (Sum.inl.inj huw) _) |
                  exact hx_sep ⟨(u, w), hne, by tauto, hs1.trans hs2.symm⟩
                    (congrFun (Sum.inr.inj huw) _)
          refine ⟨x, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨mem_univ x, hx_inj, hx_adj⟩, hx_sep⟩, ?_⟩
          ext i; dsimp only [mkPt]; cases hi : eVar.symm i with
          | none => rw [show i = eVar none by rw [← hi, eVar.apply_symm_apply],
              eq_inv_of_mul_eq_one_left hmul1]
          | some sc => rw [show i = eVar (some sc) by rw [← hi, eVar.apply_symm_apply]]
      have hd := hDich F Pγ hPγ_deg; rwa [← hcard_eq] at hd
    by_cases hex_big : ∃ γ : PairsSame → Fin b, C₀ < #(subFinset γ)
    · obtain ⟨γ, hγ⟩ := hex_big; rcases hsub_dich γ with hle | hge
      · omega
      · exact Or.inr (hge.trans (Nat.mul_le_mul_left C₀
          (Finset.card_le_card (Finset.filter_subset _ _))))
    · push Not at hex_big; left
      exact (Finset.card_le_card hcover).trans <| Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun γ _ ↦ hex_big γ).trans <| by
          simpa [Fintype.card_pi] using
            Nat.mul_le_mul_right C₀ (Nat.pow_le_pow_right hb1 hcard_PairsSame)
  · left
    rw [show extensionFinset H' R φ τ ω = ∅ by
      ext x; simp only [extensionFinset, Finset.mem_filter, mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨hinj, hadj⟩; apply hcompat
      refine ⟨fun r₁ r₂ hr ↦ Subtype.ext (hinj (by simp [extVertex, r₁.property, r₂.property, hr])),
        fun u v huv hside ↦ ?_⟩
      have ha := hadj u v huv; rw [hext_eq x u, hext_eq x v, hside] at ha
      cases hs : sideOf v <;> rw [hs] at ha <;> exact ha, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Step 5: Prime-Field Realization, Host Monotonicity, and Bertrand Scaling -/

private lemma rootedPower_isContained_of_le_right {V : Type*} (H : SimpleGraph V)
    (R : Finset V) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    H.rootedPower R ℓ₁ ⊑ H.rootedPower R ℓ₂ :=
  ⟨⟨⟨fun | .inl u => .inl u | .inr (i, u) => .inr (Fin.castLE hℓ i, u),
    fun {x y} h ↦ by
      cases x <;> cases y <;> first | exact h | exact ⟨congrArg (Fin.castLE hℓ) h.1, h.2⟩⟩,
    fun x y h ↦ by
      cases x <;> cases y <;> first | exact congrArg Sum.inl (Sum.inl.inj h) | cases h |
        (obtain ⟨hij, huv⟩ := Prod.mk.inj (Sum.inr.inj h)
         exact congrArg Sum.inr (Prod.ext (Fin.castLE_injective hℓ hij) huv))⟩⟩

private lemma extremalNumber_mono_left_of_card_le {W : Type*} [Fintype W]
    (F : SimpleGraph W) {m n : ℕ} (hWm : Fintype.card W ≤ m) (hmn : m ≤ n) :
    extremalNumber m F ≤ extremalNumber n F := by
  classical
  conv_lhs => rw [← Fintype.card_fin m]
  rw [extremalNumber_le_iff]; intro G _ hfree
  let ι : Fin m ↪ Fin n := Fin.castLEEmb hmn; let G' : SimpleGraph (Fin n) := G.map ι
  have hfree' : F.Free G' := by
    rintro ⟨f⟩
    let NonIso : Finset W := Finset.univ.filter fun w : W ↦ ∃ w' : W, F.Adj w w'
    have hlt (w : W) (hw : w ∈ NonIso) : (f w).val < m := by
      obtain ⟨w', hww'⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨_, a, _, _, ha, _⟩ := f.toHom.map_adj hww'
      change (f.toHom w).val < m; rw [← ha]; exact a.isLt
    let g₀ : {w : W // w ∈ NonIso} ↪ Fin m :=
      ⟨fun w ↦ ⟨(f w.val).val, hlt w.val w.property⟩, fun _ _ h ↦
        Subtype.ext (f.injective (Fin.ext (congrArg (fun x : Fin m ↦ x.val) h)))⟩
    let Used : Finset (Fin m) := Finset.univ.map g₀
    have hcard_rem : #(Finset.univ \ NonIso) ≤ #(Finset.univ \ Used) := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ NonIso)
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Used)
      have h3 : #Used = #NonIso := by simp [Used, NonIso]
      simp only [Finset.card_univ, Fintype.card_fin] at h1 h2; omega
    let g₁ : {w : W // w ∈ Finset.univ \ NonIso} ↪ {x : Fin m // x ∈ Finset.univ \ Used} :=
      ((Finset.univ \ NonIso).equivFin.toEmbedding.trans (Fin.castLEEmb hcard_rem)).trans
        (Finset.univ \ Used).equivFin.symm.toEmbedding
    let g (w : W) : Fin m :=
      if hw : w ∈ NonIso then g₀ ⟨w, hw⟩ else (g₁ ⟨w, Finset.mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩).val
    have hg_inj : Function.Injective g := fun w₁ w₂ heq ↦ by
      dsimp only [g] at heq; by_cases h1 : w₁ ∈ NonIso <;> by_cases h2 : w₂ ∈ NonIso
      · rw [dite_eq_left h1, dite_eq_left h2] at heq; exact congrArg Subtype.val (g₀.injective heq)
      · rw [dite_eq_left h1, dite_eq_right h2] at heq
        have hmem : (g₁ ⟨w₂, Finset.mem_sdiff.mpr ⟨mem_univ w₂, h2⟩⟩).val ∈ Used :=
          heq ▸ Finset.mem_map.mpr ⟨⟨w₁, h1⟩, mem_univ _, rfl⟩
        exact False.elim ((Finset.mem_sdiff.mp (g₁ _).property).2 hmem)
      · rw [dite_eq_right h1, dite_eq_left h2] at heq
        have hmem : (g₁ ⟨w₁, Finset.mem_sdiff.mpr ⟨mem_univ w₁, h1⟩⟩).val ∈ Used :=
          heq.symm ▸ Finset.mem_map.mpr ⟨⟨w₂, h2⟩, mem_univ _, rfl⟩
        exact False.elim ((Finset.mem_sdiff.mp (g₁ _).property).2 hmem)
      · rw [dite_eq_right h1, dite_eq_right h2] at heq
        exact congrArg Subtype.val (g₁.injective (Subtype.ext heq))
    refine hfree ⟨⟨⟨g, fun {u v} huv ↦ ?_⟩, hg_inj⟩⟩
    have hgu : ι (g u) = f.toHom u := by
      dsimp only [g]
      rw [dite_eq_left (Finset.mem_filter.mpr ⟨mem_univ u, v, huv⟩)]; exact Fin.ext rfl
    have hgv : ι (g v) = f.toHom v := by
      dsimp only [g]
      rw [dite_eq_left (Finset.mem_filter.mpr ⟨mem_univ v, u, huv.symm⟩)]; exact Fin.ext rfl
    obtain ⟨_, a, b, hab, ha, hb⟩ := f.toHom.map_adj huv
    rw [← hgu] at ha; rw [← hgv] at hb; rwa [← ι.injective ha, ← ι.injective hb]
  have hle := card_edgeFinset_le_extremalNumber hfree'
  have hcard_eq : #G'.edgeFinset = #G.edgeFinset := by convert G.card_edgeFinset_map ι
  rwa [hcard_eq, Fintype.card_fin] at hle

/-- Prime-field realization on `2 * q ^ b` vertices via Markov + union bound + Chebyshev. -/
private lemma exists_prime_extremalNumber_rootedPower_ge {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} [DecidableRel H'.Adj] {R : Finset V}
    (hbal : H'.IsBalancedRooted R)
    (hab : #(Finset.univ \ R) ≤ #(H'.incidentEdgeFinset (Finset.univ \ R))) :
    let a := #(Finset.univ \ R); let b := #(H'.incidentEdgeFinset (Finset.univ \ R))
    ∃ (ℓ₀ Q₀ : ℕ), 1 ≤ ℓ₀ ∧ 16 ≤ Q₀ ∧ ∀ q : ℕ, q.Prime → Q₀ ≤ q →
      q ^ (2 * b - a) ≤ 2 * extremalNumber (2 * q ^ b) (H'.rootedPower R ℓ₀) := by
  classical
  set a := #(Finset.univ \ R); set b := #(H'.incidentEdgeFinset (Finset.univ \ R))
  have ha1 : 1 ≤ a := hbal.2.1.card_pos; have hb1 : 1 ≤ b := ha1.trans hab
  let p := #R * b + 1; let d := p * b; have hd1 : 1 ≤ d := Nat.mul_pos (Nat.succ_pos _) hb1
  obtain ⟨B₀, C₀, _, _, hDich⟩ := exists_extensionFinset_dichotomy H' R b d hb1
  let ℓ₀ := 2 ^ a * B₀ + 1; let N := #R + p * a
  let K := 4 * 2 ^ (#R + a) * C₀ ^ p * N ^ N; let Q₀ := max 16 (K + 1)
  refine ⟨ℓ₀, Q₀, Nat.succ_pos _, le_max_left _ _, fun q hq_prime hqQ ↦ ?_⟩
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let F := ZMod q; have hcardF : Fintype.card F = q := ZMod.card q
  let R₀ := {v : V // v ∈ R}; let S₀ := {v : V // v ∉ R}; let Ω := S₀ → PolySpace b d F
  have hcardR₀ : Fintype.card R₀ = #R := Fintype.card_coe R
  have hcardS₀ : Fintype.card S₀ = a := card_subtype_notMem R
  let BadFor (φ : R₀ → (Fin b → F) ⊕ (Fin b → F)) (τ : S₀ → Bool) : Finset Ω :=
    Finset.univ.filter fun ω : Ω ↦ B₀ < #(extensionFinset H' R φ τ ω)
  have hBadFor_le (φ : R₀ → (Fin b → F) ⊕ (Fin b → F)) (τ : S₀ → Bool) :
      #(BadFor φ τ) * q ^ p ≤ C₀ ^ p * N ^ N * Fintype.card Ω := by
    have hpt (ω : Ω) (hω : ω ∈ BadFor φ τ) :
        q ^ p ≤ C₀ ^ p * #(extensionFinset H' R φ τ ω) ^ p := by
      have := (Finset.mem_filter.mp hω).2; rcases hDich F φ τ ω with hle | hge
      · omega
      · rw [hcardF] at hge; simpa [Nat.mul_pow] using Nat.pow_le_pow_left hge p
    have hmom : ∑ ω : Ω, #(extensionFinset H' R φ τ ω) ^ p ≤ N ^ N * Fintype.card Ω :=
      sum_card_extensionFinset_pow_le hbal rfl (Nat.le_succ _) φ τ
    refine (by simp : #(BadFor φ τ) * q ^ p = ∑ _ω ∈ BadFor φ τ, q ^ p).trans_le <|
      (Finset.sum_le_sum hpt).trans <|
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans ?_
    rw [← Finset.mul_sum]; exact (Nat.mul_le_mul_left _ hmom).trans_eq (Nat.mul_assoc _ _ _).symm
  let BadExt : Finset Ω := Finset.univ.filter fun ω : Ω ↦
    ∃ (φ : R₀ → (Fin b → F) ⊕ (Fin b → F)) (τ : S₀ → Bool), B₀ < #(extensionFinset H' R φ τ ω)
  have hBadExt_sub : BadExt ⊆
      (Finset.univ : Finset ((R₀ → (Fin b → F) ⊕ (Fin b → F)) × (S₀ → Bool))).biUnion
        (fun φτ ↦ BadFor φτ.1 φτ.2) := fun ω hω ↦ by
    obtain ⟨φ, τ, hφτ⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr ⟨(φ, τ), mem_univ _, Finset.mem_filter.mpr ⟨mem_univ ω, hφτ⟩⟩
  have hcard_φτ : Fintype.card ((R₀ → (Fin b → F) ⊕ (Fin b → F)) × (S₀ → Bool)) =
      2 ^ (#R + a) * q ^ (#R * b) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool, hcardF, Finset.prod_const, Finset.card_univ, hcardR₀, hcardS₀]
    rw [← two_mul, Nat.mul_pow, Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm b #R]; ring
  have hBadExt_mul : 4 * #BadExt < 2 * Fintype.card Ω := by
    have h1 : 4 * #BadExt * q ^ p ≤ K * q ^ (#R * b) * Fintype.card Ω := by
      refine (Nat.mul_le_mul_right (q ^ p) (Nat.mul_le_mul_left 4
        ((Finset.card_le_card hBadExt_sub).trans Finset.card_biUnion_le))).trans ?_
      rw [Nat.mul_assoc, Finset.sum_mul]
      refine (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun φτ _ ↦ hBadFor_le φτ.1 φτ.2)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_φτ]; dsimp only [K]; ring
    have hKq : K < 2 * q := by have := (le_max_right 16 (K + 1)).trans hqQ; omega
    have hΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨0⟩
    have hq_pos : 0 < q ^ (#R * b) := pow_pos hq_prime.pos _
    rw [show q ^ p = q ^ (#R * b) * q by dsimp only [p]; rw [Nat.pow_succ]] at h1
    exact Nat.lt_of_mul_lt_mul_right (h1.trans_lt (by
      rw [show 2 * Fintype.card Ω * (q ^ (#R * b) * q) = (2 * q) * q ^ (#R * b) * Fintype.card Ω by
        ring]; gcongr))
  let BadEdge : Finset Ω := Finset.univ.filter fun ω : Ω ↦
    2 * (crossEdgeCount ω : ℝ) < (Fintype.card F : ℝ) ^ (2 * b - Fintype.card S₀)
  have hBadEdge_mul : 4 * #BadEdge ≤ Fintype.card Ω :=
    card_filter_low_crossEdgeCount_mul_four_le (hcardS₀.symm ▸ ha1) (hcardS₀.symm ▸ hab) hd1
      (by rw [hcardF]; exact (le_max_left 16 (K + 1)).trans hqQ)
  obtain ⟨ω₀, -, hω₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by have := Finset.card_union_le BadExt BadEdge; omega : #(BadExt ∪ BadEdge) < Fintype.card Ω)
  rw [Finset.mem_union, not_or] at hω₀_not
  have hfree : (H'.rootedPower R ℓ₀).Free (algBipGraph ω₀) :=
    rootedPower_free_of_card_extensionFinset_le hbal.2.1 (fun φ τ ↦ by
      by_contra! hgt; exact hω₀_not.1 (Finset.mem_filter.mpr ⟨mem_univ ω₀, φ, τ, hgt⟩))
      (Nat.lt_succ_self _)
  have hedge_ge : q ^ (2 * b - a) ≤ 2 * crossEdgeCount ω₀ := by
    have h := not_lt.mp fun hlt ↦ hω₀_not.2 (Finset.mem_filter.mpr ⟨mem_univ ω₀, hlt⟩)
    rw [hcardF, hcardS₀] at h; exact_mod_cast h
  have hex_ge :
      #(algBipGraph ω₀).edgeFinset ≤ extremalNumber (2 * q ^ b) (H'.rootedPower R ℓ₀) := by
    rw [show 2 * q ^ b = Fintype.card ((Fin b → F) ⊕ (Fin b → F)) by
      simp [Fintype.card_sum, Fintype.card_pi, hcardF, two_mul]]
    exact card_edgeFinset_le_extremalNumber hfree
  exact hedge_ge.trans (Nat.mul_le_mul_left 2 ((crossEdgeCount_le_card_edgeFinset ω₀).trans hex_ge))

end BukhConlonAux

/-- **Bukh–Conlon Rooted-Power Lower Bound** (Bukh–Conlon 2018; Kang–Kim–Liu 2021):
for every finite balanced rooted graph `(H, R)` with `1 ≤ H.rootedDensity R` (including every
finite balanced rooted bipartite graph, with no independent-roots hypothesis required), there
exists `ℓ₀ ≥ 1` such that for every `ℓ ≥ ℓ₀`, there exist `c > 0` and `N₀ : ℕ` with
`c * (n : ℝ) ^ (2 - 1 / H.rootedDensity R) ≤ (extremalNumber n (H.rootedPower R ℓ) : ℝ)` for all
`n ≥ N₀`. -/
theorem exists_le_extremalNumber_rootedPower {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {R : Finset V}
    (hbal : H.IsBalancedRooted R) (hρ : 1 ≤ H.rootedDensity R) :
    ∃ ℓ₀ ≥ 1, ∀ ℓ ≥ ℓ₀, ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (2 - 1 / H.rootedDensity R) ≤
        (extremalNumber n (H.rootedPower R ℓ) : ℝ) := by
  let H' := H.deleteRootEdges R
  have hbal' : H'.IsBalancedRooted R := (H.isBalancedRooted_deleteRootEdges_iff R).mpr hbal
  set a := #(Finset.univ \ R); set b := #(H'.incidentEdgeFinset (Finset.univ \ R))
  have ha1 : 1 ≤ a := hbal'.2.1.card_pos
  have hρ' : 1 ≤ H'.rootedDensity R := by rwa [H.rootedDensity_deleteRootEdges_eq R]
  have hab : a ≤ b := by
    have hle := (le_rootedDensityOn_iff hbal'.2.1).mp hρ'; rw [one_mul] at hle; exact_mod_cast hle
  have hb1 : 1 ≤ b := ha1.trans hab; have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hexp_eq : 2 - 1 / H.rootedDensity R = ((2 * b - a : ℕ) : ℝ) / (b : ℝ) := by
    rw [← H.rootedDensity_deleteRootEdges_eq R, rootedDensity_def, rootedDensityOn_def]
    change 2 - 1 / ((b : ℝ) / (a : ℝ)) = ((2 * b - a : ℕ) : ℝ) / (b : ℝ)
    rw [one_div_div, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; field_simp [hb_pos.ne']
  obtain ⟨ℓ₀, Q₀, hℓ₀1, hQ₀16, hprime_bound⟩ :=
    BukhConlonAux.exists_prime_extremalNumber_rootedPower_ge hbal' hab
  refine ⟨ℓ₀, hℓ₀1, fun ℓ hℓ ↦ ?_⟩
  let wCard := Fintype.card (RootedPowerVertex R ℓ); let M₀ := max (2 * Q₀) (wCard + 2)
  let c : ℝ := (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 * b - a) *
    ((1 / 2 : ℝ) ^ (((2 * b - a : ℕ) : ℝ) / (b : ℝ)))
  refine ⟨c, by positivity, 2 * M₀ ^ b, fun n hn ↦ ?_⟩
  let x : ℝ := ((n : ℝ) / 2) ^ (1 / (b : ℝ)); let M : ℕ := ⌊x⌋₊
  have hM₀_ge : 32 ≤ M₀ := le_trans (by omega) (le_max_left (2 * Q₀) (wCard + 2))
  have hM₀_le_M : M₀ ≤ M := Nat.le_floor <| by
    have hreal : (2 : ℝ) * (M₀ : ℝ) ^ b ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 := Real.rpow_le_rpow (by positivity) (by linarith : (M₀ : ℝ) ^ b ≤ (n : ℝ) / 2)
      (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
    rwa [← Real.rpow_natCast (M₀ : ℝ) b, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hb_pos.ne', Real.rpow_one] at h1
  have h2Mb_le_n : 2 * M ^ b ≤ n := by
    have h1 := Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity : 0 ≤ x))
      (by positivity : (0 : ℝ) ≤ (b : ℝ))
    rw [Real.rpow_natCast, show x ^ (b : ℝ) = (n : ℝ) / 2 by
      dsimp only [x]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hb_pos.ne',
        Real.rpow_one]] at h1
    exact_mod_cast (by linarith : (2 : ℝ) * (M : ℝ) ^ b ≤ (n : ℝ))
  obtain ⟨q, hq_prime, hq_gt, hq_le_2div⟩ := Nat.exists_prime_lt_and_le_two_mul (M / 2) (by omega)
  have h2qb_le_n : 2 * q ^ b ≤ n :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hq_le_2div.trans (Nat.mul_div_le M 2)) b)).trans
      h2Mb_le_n
  have hwCard_le : wCard ≤ 2 * q ^ b := by
    have := le_max_right (2 * Q₀) (wCard + 2); have := Nat.le_self_pow (by omega : b ≠ 0) q; omega
  have hex_mono : extremalNumber (2 * q ^ b) (H'.rootedPower R ℓ₀) ≤
      extremalNumber n (H.rootedPower R ℓ) :=
    ((H.rootedPower_deleteRootEdges_isContained R ℓ₀).trans
      (BukhConlonAux.rootedPower_isContained_of_le_right H R hℓ)).extremalNumber_le.trans
      (BukhConlonAux.extremalNumber_mono_left_of_card_le (H.rootedPower R ℓ) hwCard_le h2qb_le_n)
  have hq_real_ge : x / 4 ≤ (q : ℝ) := by
    have := Nat.lt_floor_add_one x; have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have : (M : ℝ) ≤ 2 * q := by exact_mod_cast (by omega : M ≤ 2 * q)
    linarith
  have hpow_ge : c * (n : ℝ) ^ (2 - 1 / H.rootedDensity R) ≤ ((q : ℝ) ^ (2 * b - a)) / 2 := by
    rw [hexp_eq]
    have hstep1 := pow_le_pow_left₀ (by positivity) hq_real_ge (2 * b - a)
    rw [show (x / 4) ^ (2 * b - a) = (1 / 4 : ℝ) ^ (2 * b - a) * x ^ (2 * b - a) by
      rw [div_eq_inv_mul, mul_pow]; norm_num,
      show x ^ (2 * b - a) = ((1 / 2 : ℝ) ^ (((2 * b - a : ℕ) : ℝ) / (b : ℝ))) *
          (n : ℝ) ^ (((2 * b - a : ℕ) : ℝ) / (b : ℝ)) by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          div_eq_mul_inv, mul_comm (n : ℝ) (2 : ℝ)⁻¹, Real.mul_rpow (by positivity) (by positivity)]
        norm_num] at hstep1
    dsimp only [c]; linarith
  have hreal : (q : ℝ) ^ (2 * b - a) ≤ 2 * (extremalNumber n (H.rootedPower R ℓ) : ℝ) := by
    exact_mod_cast (hprime_bound q hq_prime (by omega)).trans (Nat.mul_le_mul_left 2 hex_mono)
  linarith

/-- Asymptotic Big-O form of the **Bukh–Conlon Rooted-Power Lower Bound**: for every finite
balanced rooted graph `(H, R)` with `1 ≤ H.rootedDensity R`, there exists `ℓ₀ ≥ 1` such that for
every `ℓ ≥ ℓ₀`,
`(fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / H.rootedDensity R)) =O[atTop]
  fun n : ℕ ↦ (extremalNumber n (H.rootedPower R ℓ) : ℝ)`. -/
theorem rpow_isBigO_extremalNumber_rootedPower {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {R : Finset V}
    (hbal : H.IsBalancedRooted R) (hρ : 1 ≤ H.rootedDensity R) :
    ∃ ℓ₀ ≥ 1, ∀ ℓ ≥ ℓ₀,
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / H.rootedDensity R)) =O[atTop]
        fun n : ℕ ↦ (extremalNumber n (H.rootedPower R ℓ) : ℝ) := by
  obtain ⟨ℓ₀, hℓ₀, hbound⟩ := exists_le_extremalNumber_rootedPower hbal hρ
  refine ⟨ℓ₀, hℓ₀, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨c, hc, N₀, hN₀⟩ := hbound ℓ hℓ
  refine IsBigO.of_bound c⁻¹ (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
    le_inv_mul_iff₀ hc]; exact hN₀ n hn

/-- Concrete `[Nontrivial]` witness on `(completeGraph (Fin 2), {0})`: the Bukh–Conlon lower bound
yields `(fun n : ℕ ↦ (n : ℝ)) =O[atTop] fun n : ℕ ↦ (extremalNumber n ... : ℝ)` for all
sufficiently large rooted powers of $K_2$, matching the linear upper bound
`extremalNumber_completeBipartiteGraph_one_le`. -/
theorem isBigO_extremalNumber_rootedPower_completeGraph_fin_two :
    ∃ ℓ₀ ≥ 1, ∀ ℓ ≥ ℓ₀,
      (fun n : ℕ ↦ (n : ℝ)) =O[atTop] fun n : ℕ ↦
        (extremalNumber n ((completeGraph (Fin 2)).rootedPower ({0} : Finset (Fin 2)) ℓ) : ℝ) := by
  obtain ⟨ℓ₀, hℓ₀, hO⟩ := rpow_isBigO_extremalNumber_rootedPower
    isBalancedRooted_completeGraph_fin_two (by rw [rootedDensity_completeGraph_fin_two])
  refine ⟨ℓ₀, hℓ₀, fun ℓ hℓ ↦ ?_⟩
  have h := hO ℓ hℓ; rw [rootedDensity_completeGraph_fin_two] at h
  rwa [show (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - 1 / 1)) = fun n : ℕ ↦ (n : ℝ) by
    ext n; norm_num] at h

end SimpleGraph
