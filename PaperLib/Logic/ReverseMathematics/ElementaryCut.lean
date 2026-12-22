module

public import PaperLib.Computability.Primrec.KalmarElementary
public import PaperLib.Logic.ReverseMathematics.WeakArithmetic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Hypernatural Ultrapower, Elementary-Closed Cut, and Nonstandard Models of $\mathsf{RCA}_0^*$

This module constructs a genuine nonstandard model of $\mathsf{EFA} = \mathsf{I}\Sigma^0_0 + \exp$
and Simpson–Smith's weak second-order subsystem $\mathsf{RCA}_0^*$ (together with
$\mathsf{B}\Sigma^0_1$) that refutes $\mathsf{I}\Sigma^0_1$ and $\mathsf{RCA}_0$, via the
elementary-closed proper cut inside the hyperfilter ultrapower of $\mathbb{N}$.

## Main declarations

- `HyperNat`, `hyperNat_def`, `HyperNat.ofSeq`, `HyperNat.ofSeq_def`, `HyperNat.omega`,
  `HyperNat.omega_def`, `HyperNat.instExpArithHyperNat`, `HyperNat.iterExp2_ofSeq`,
  `HyperNat.natCast_lt_omega`, `HyperNat.internalSet`, `HyperNat.internalSet_def`,
  `HyperNat.InternalSets`, `HyperNat.internalSets_def`, `HyperNat.eval_ofSeq`,
  `HyperNat.holds_ofSeq_iff`, `HyperNat.holds_ofSeq_empty_iff`,
  `HyperNat.modelsInduction_internalSets`, `HyperNat.modelsISigma_internalSets`,
  `HyperNat.modelsISigma_empty`: hypernatural ultrapower, Łoś transfer, and full induction.
- `ElemCut`, `elemCut_def`, `ElemCut.omega`, `ElemCut.omega_def`, `ElemCut.mem_of_le`,
  `ElemCut.instExpArithElemCut`, `ElemCut.natCast_lt_omega`, `ElemCut.eval_val`,
  `ElemCut.holds_isSigma0_iff`, `ElemCut.modelsISigma0_empty`, `ElemCut.modelsBSigma1_empty`:
  elementary-closed cut inside `HyperNat`, $\Sigma^0_0$-absoluteness, $\mathsf{I}\Sigma^0_0$, and
  $\mathsf{B}\Sigma^0_1$ without set parameters.
- `ElemCut.Delta1Def`, `ElemCut.delta1Def_def`, `ElemCut.mem_delta1Def_iff`,
  `ElemCut.exists_sigma1_pi1_elim_delta1`, `ElemCut.exists_sigma1_elim_delta1`,
  `ElemCut.exists_pi1_elim_delta1`, `ElemCut.modelsDelta1CA`, `ElemCut.modelsISigma0`,
  `ElemCut.modelsBSigma1`, `ElemCut.modelsRCA0Star`: genuine nonstandard model
  `(ElemCut, ElemCut.Delta1Def)` of $\mathsf{RCA}_0^* + \mathsf{B}\Sigma^0_1$.
- `ElemCut.not_mem_of_eventually_iterExpTwo_lt`, `ModelsRCA0Star.isCodedFun_ite_lt_seqAt`,
  `ElemCut.exists_seqCode_of_hyperFun_lt_exp2`, `ElemCut.exists_seqCode_of_hyperFun`,
  `ElemCut.holds_pi2_false_of_super_elementary`, `ElemCut.not_modelsISigma_one`,
  `ElemCut.not_modelsRCA0`, `exists_modelsRCA0Star_not_modelsRCA0`,
  `exists_modelsRCA0Star_modelsBSigma1_not_modelsRCA0`: non-elementary $\Pi^0_2$-independence,
  hyperfunction sequence coding, and separation of $\mathsf{RCA}_0^*$ from $\mathsf{RCA}_0$.

## References

* Stephen G. Simpson (2009), Subsystems of Second Order Arithmetic (2nd ed., Cambridge
  University Press), for L2 syntax/semantics, RCA₀, ACA₀, Σ⁰₁-CA / ranges of injections, and
  König's lemma in ACA₀.
* Stephen G. Simpson and Rick L. Smith (1986), Factorization of polynomials and Σ⁰₁ induction,
  Annals of Pure and Applied Logic 31, 289–306, for L2^exp, RCA₀*, and elementary-cut
  nonstandard models.
* Saharon Shelah (1988), Primitive recursive bounds for van der Waerden numbers, Journal of the
  American Mathematical Society 1(3), 683–697, for the single-induction proof of Hales–Jewett
  and finite van der Waerden in IΣ⁰₁.
* Jeffry L. Hirst (1987), Combinatorics in Subsystems of Second Order Arithmetic (PhD thesis,
  Pennsylvania State University), for the equivalence RT¹_{<∞} ↔ BΣ⁰₂ (refined to RCA₀* by Keita
  Yokoyama)
-/

@[expose] public section
noncomputable section
open Filter

section HypernaturalUltrapower

/-- Hypernatural numbers: the ultrapower of $\mathbb{N}$ along `Filter.hyperfilter ℕ`. -/
def HyperNat : Type := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ

/-- Definitional unfolding of `HyperNat`. -/
theorem hyperNat_def : HyperNat = Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ := rfl

namespace HyperNat

/-- Canonical quotient map from sequences $\mathbb{N} \to \mathbb{N}$ into `HyperNat`. -/
def ofSeq (f : ℕ → ℕ) : HyperNat := (f : Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ)

/-- Definitional unfolding of `HyperNat.ofSeq`. -/
theorem ofSeq_def (f : ℕ → ℕ) :
    ofSeq f = (f : Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ) := rfl

/-- Every element of `HyperNat` is represented by a sequence $\mathbb{N} \to \mathbb{N}$. -/
theorem ofSeq_surjective : Function.Surjective ofSeq := Quot.exists_rep

@[simp, grind =] theorem ofSeq_eq_iff {f g : ℕ → ℕ} :
    ofSeq f = ofSeq g ↔ ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n = g n :=
  Filter.Germ.coe_eq

/-- Exponential arithmetic structure `ExpArith` on `HyperNat`. -/
instance instExpArithHyperNat : ExpArith HyperNat :=
  let _ : CommSemiring HyperNat :=
    inferInstanceAs (CommSemiring (Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ))
  let _ : PartialOrder HyperNat :=
    inferInstanceAs (PartialOrder (Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ))
  let _ : ExistsAddOfLE HyperNat :=
    inferInstanceAs (ExistsAddOfLE (Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) ℕ))
  have hlt_iff : ∀ {f g : ℕ → ℕ}, ofSeq f < ofSeq g ↔
      ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n < g n := by
    intro f g
    rw [lt_iff_le_not_ge]
    change (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n ≤ g n) ∧
      ¬ (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), g n ≤ f n) ↔ _
    rw [← Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ), ← Filter.eventually_and]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ (lt_iff_le_not_ge).symm)
  let _ : LinearOrder HyperNat :=
    { (inferInstance : PartialOrder HyperNat) with
      le_total x y := Filter.Germ.inductionOn₂ x y fun f g ↦
        (Ultrafilter.eventually_or (f := Filter.hyperfilter ℕ)).mp
          (Filter.Eventually.of_forall fun n ↦ le_total (f n) (g n))
      toDecidableLE := Classical.decRel _ }
  let _ : IsStrictOrderedRing HyperNat :=
    { add_le_add_left x y h z := Filter.Germ.inductionOn₃ x y z
        (fun _ _ _ hle ↦ (Filter.Germ.coe_le.mp hle).mono fun _ hn ↦ Nat.add_le_add_right hn _) h
      le_of_add_le_add_left x y z h := Filter.Germ.inductionOn₃ x y z
        (fun _ _ _ hle ↦ (Filter.Germ.coe_le.mp hle).mono fun _ hn ↦
          Nat.le_of_add_le_add_left hn) h
      zero_le_one := Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun _ ↦ Nat.zero_le 1)
      exists_pair_ne := ⟨0, 1, fun h ↦ by
        obtain ⟨_, hn⟩ := (ofSeq_eq_iff.mp h).exists; exact Nat.zero_ne_one hn⟩
      mul_lt_mul_of_pos_left x hx y z hyz := Filter.Germ.inductionOn₃ x y z
        (fun _ _ _ h1 h2 ↦ hlt_iff.mpr <|
          (hlt_iff.mp h1).mp <| (hlt_iff.mp h2).mono fun _ ↦ mul_lt_mul_of_pos_left) hx hyz
      mul_lt_mul_of_pos_right x hx y z hyz := Filter.Germ.inductionOn₃ x y z
        (fun _ _ _ h1 h2 ↦ hlt_iff.mpr <|
          (hlt_iff.mp h1).mp <| (hlt_iff.mp h2).mono fun _ ↦ mul_lt_mul_of_pos_right) hx hyz }
  let _ : CanonicallyOrderedAdd HyperNat :=
    { le_add_self x y := Filter.Germ.inductionOn₂ x y fun f g ↦
        Filter.Eventually.of_forall fun n ↦ Nat.le_add_left (f n) (g n)
      le_self_add x y := Filter.Germ.inductionOn₂ x y fun f g ↦
        Filter.Eventually.of_forall fun n ↦ Nat.le_add_right (f n) (g n) }
  let _ : SuccAddOrder HyperNat :=
    { succ x := x + 1
      le_succ _ := le_self_add
      max_of_succ_le {x} h :=
        absurd h (not_le_of_gt (lt_add_of_pos_right x (zero_lt_one : (0 : HyperNat) < 1)))
      succ_le_of_lt {x y} hlt := Filter.Germ.inductionOn₂ x y
        (fun _ _ h ↦ (hlt_iff.mp h).mono fun _ hn ↦ Nat.succ_le_of_lt hn) hlt
      succ_eq_add_one _ := rfl }
  { toCommSemiring := inferInstance
    toLinearOrder := inferInstance
    toIsStrictOrderedRing := inferInstance
    toCanonicallyOrderedAdd := inferInstance
    toSuccAddOrder := inferInstance
    exp2 := Filter.Germ.map (fun n : ℕ ↦ 2 ^ n)
    exp2_zero := ofSeq_eq_iff.mpr (Filter.Eventually.of_forall fun _ ↦ rfl)
    exp2_succ x := Filter.Germ.inductionOn x fun f ↦
      ofSeq_eq_iff.mpr (Filter.Eventually.of_forall fun n ↦ by
        change 2 ^ (f n + 1) = 2 ^ f n + 2 ^ f n; rw [pow_succ, mul_two])
    exp2_add x y := Filter.Germ.inductionOn₂ x y fun f g ↦
      ofSeq_eq_iff.mpr (Filter.Eventually.of_forall fun n ↦ pow_add 2 (f n) (g n))
    exp2_mono x y h := Filter.Germ.inductionOn₂ x y
      (fun _ _ hle ↦ (Filter.Germ.coe_le.mp hle).mono fun _ hn ↦
        Nat.pow_le_pow_right (by decide) hn) h
    lt_exp2 x := Filter.Germ.inductionOn x fun f ↦
      hlt_iff.mpr (Filter.Eventually.of_forall fun n ↦ Nat.lt_two_pow_self) }

instance : Inhabited HyperNat := ⟨0⟩

@[simp, grind =] theorem ofSeq_le_iff {f g : ℕ → ℕ} :
    ofSeq f ≤ ofSeq g ↔ ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n ≤ g n := Iff.rfl

@[simp, grind =] theorem ofSeq_lt_iff {f g : ℕ → ℕ} :
    ofSeq f < ofSeq g ↔ ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n < g n := by
  rw [lt_iff_le_not_ge, ofSeq_le_iff, ofSeq_le_iff,
    ← Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ), ← Filter.eventually_and]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ (lt_iff_le_not_ge).symm)

@[simp, grind =] theorem ofSeq_zero : ofSeq (fun _ ↦ 0) = 0 := rfl

@[simp, grind =] theorem ofSeq_one : ofSeq (fun _ ↦ 1) = 1 := rfl

@[simp, grind =] theorem ofSeq_add (f g : ℕ → ℕ) :
    ofSeq f + ofSeq g = ofSeq (fun n ↦ f n + g n) := rfl

@[simp, grind =] theorem ofSeq_mul (f g : ℕ → ℕ) :
    ofSeq f * ofSeq g = ofSeq (fun n ↦ f n * g n) := rfl

@[simp, grind =] theorem ofSeq_natCast (c : ℕ) : (c : HyperNat) = ofSeq (fun _ ↦ c) := rfl

@[simp, grind =] theorem exp2_ofSeq (f : ℕ → ℕ) :
    ExpArith.exp2 (ofSeq f) = ofSeq (fun n ↦ 2 ^ f n) := rfl

/-- The diagonal nonstandard element $\omega = [\mathrm{id}]$ in `HyperNat`. -/
def omega : HyperNat := ofSeq id

/-- Definitional unfolding of `HyperNat.omega`. -/
theorem omega_def : omega = ofSeq id := rfl

/-- Every standard natural number is strictly below `HyperNat.omega`. -/
theorem natCast_lt_omega (c : ℕ) : (c : HyperNat) < omega := by
  rw [ofSeq_natCast, omega_def, ofSeq_lt_iff]
  exact Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (Filter.eventually_gt_atTop c)

/-- Iterated base-$2$ exponentiation on `HyperNat` acts pointwise on representing sequences. -/
@[simp, grind =] theorem iterExp2_ofSeq (k : ℕ) (f : ℕ → ℕ) :
    ExpArith.iterExp2 k (ofSeq f) = ofSeq (fun n ↦ Nat.iterExpTwo k (f n)) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Internal subset of `HyperNat` determined by a sequence $A : \mathbb{N} \to
\mathcal{P}(\mathbb{N})$. -/
def internalSet (A : ℕ → Set ℕ) : Set HyperNat :=
  {x : HyperNat | ∀ f : ℕ → ℕ, ofSeq f = x →
    ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n ∈ A n}

/-- Definitional unfolding of `HyperNat.internalSet`. -/
theorem internalSet_def (A : ℕ → Set ℕ) :
    internalSet A = {x : HyperNat | ∀ f : ℕ → ℕ, ofSeq f = x →
      ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), f n ∈ A n} := rfl

@[simp, grind =] theorem ofSeq_mem_internalSet_iff (A : ℕ → Set ℕ) (g : ℕ → ℕ) :
    ofSeq g ∈ internalSet A ↔ ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), g n ∈ A n := by
  refine ⟨fun h ↦ h g rfl, fun hg f hfg ↦ ?_⟩
  filter_upwards [ofSeq_eq_iff.mp hfg, hg] with n hn hgn; rwa [hn]

/-- Family of all internal subsets of `HyperNat`. -/
def InternalSets : Set (Set HyperNat) := Set.range internalSet

/-- Definitional unfolding of `HyperNat.InternalSets`. -/
theorem internalSets_def : InternalSets = Set.range internalSet := rfl

@[simp, grind =] theorem mem_internalSets_iff {X : Set HyperNat} :
    X ∈ InternalSets ↔ ∃ A : ℕ → Set ℕ, internalSet A = X := Iff.rfl

/-- Evaluation of an $\mathcal{L}_2^{\mathrm{exp}}$ term on sequence representatives acts
pointwise. -/
theorem eval_ofSeq {m : ℕ} (t : L2Term m) (f : Fin m → ℕ → ℕ) :
    t.eval (fun i ↦ ofSeq (f i)) = ofSeq (fun n ↦ t.eval (fun i ↦ f i n)) := by
  induction t with
  | var _ => rfl
  | zero => exact ofSeq_zero.symm
  | one => exact ofSeq_one.symm
  | add _ _ ih₁ ih₂ => simp only [L2Term.eval_add, ih₁, ih₂, ofSeq_add]
  | mul _ _ ih₁ ih₂ => simp only [L2Term.eval_mul, ih₁, ih₂, ofSeq_mul]
  | exp2 _ ih => simp only [L2Term.eval_exp2, ih, exp2_ofSeq]; rfl

private theorem snoc_ofSeq {m : ℕ} (f : Fin m → ℕ → ℕ) (g : ℕ → ℕ) :
    Fin.snoc (α := fun _ ↦ HyperNat) (fun i ↦ ofSeq (f i)) (ofSeq g) =
      fun i ↦ ofSeq (Fin.snoc (α := fun _ ↦ ℕ → ℕ) f g i) := by
  ext i; cases i using Fin.lastCases <;> simp

private theorem snoc_apply_nat {m : ℕ} (f : Fin m → ℕ → ℕ) (g : ℕ → ℕ) (n : ℕ) :
    (fun i : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ ℕ → ℕ) f g i n) =
      Fin.snoc (fun i ↦ f i n) (g n) := by
  ext i; cases i using Fin.lastCases <;> simp

/-- **Łoś's transfer theorem** for $\mathcal{L}_2^{\mathrm{exp}}$ formulas with internal set
parameters on `HyperNat`. -/
theorem holds_ofSeq_iff {m k : ℕ} (φ : L2Formula m k)
    (f : Fin m → ℕ → ℕ) (A : Fin k → ℕ → Set ℕ) :
    φ.Holds (fun i ↦ ofSeq (f i)) (fun j ↦ internalSet (A j)) ↔
      ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        φ.Holds (fun i ↦ f i n) (fun j ↦ A j n) := by
  induction φ with
  | falsum =>
    simp only [L2Formula.holds_falsum, Filter.eventually_false_iff_eq_bot]
    exact ⟨False.elim, fun h ↦ Filter.bot_ne_hyperfilter h.symm⟩
  | eq _ _ => simp only [L2Formula.holds_eq, eval_ofSeq, ofSeq_eq_iff]
  | le _ _ => simp only [L2Formula.holds_le, eval_ofSeq, ofSeq_le_iff]
  | mem _ _ => simp only [L2Formula.holds_mem, eval_ofSeq, ofSeq_mem_internalSet_iff]
  | imp _ _ ihφ ihψ => simp only [L2Formula.holds_imp, ihφ, ihψ, Ultrafilter.eventually_imp]
  | @all m k φ ih =>
    simp only [L2Formula.holds_all]
    constructor
    · intro hall; by_contra hnot
      have hex : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
          ∃ a : ℕ, ¬ φ.Holds (Fin.snoc (fun i ↦ f i n) a) (fun j ↦ A j n) :=
        ((Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).mpr hnot).mono fun _ hn ↦ by
          push Not at hn; exact hn
      classical
      let g : ℕ → ℕ := fun n ↦
        if h : ∃ a : ℕ, ¬ φ.Holds (Fin.snoc (fun i ↦ f i n) a) (fun j ↦ A j n)
        then Classical.choose h else 0
      have hyes : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
          φ.Holds (Fin.snoc (fun i ↦ f i n) (g n)) (fun j ↦ A j n) := by
        have h := hall (ofSeq g)
        rw [snoc_ofSeq, ih (Fin.snoc (α := fun _ ↦ ℕ → ℕ) f g) A] at h
        exact h.mono fun n hn ↦ by rwa [snoc_apply_nat] at hn
      obtain ⟨n, hn_yes, hn_ex⟩ := (hyes.and hex).exists
      have hspec : ¬ φ.Holds (Fin.snoc (fun i ↦ f i n) (g n)) (fun j ↦ A j n) := by
        simp only [g, dite_eq_left hn_ex]; exact Classical.choose_spec hn_ex
      exact hspec hn_yes
    · intro hall x; obtain ⟨g, rfl⟩ := ofSeq_surjective x
      rw [snoc_ofSeq, ih (Fin.snoc (α := fun _ ↦ ℕ → ℕ) f g) A]
      exact hall.mono fun n hn ↦ by rw [snoc_apply_nat]; exact hn (g n)

/-- Łoś's transfer theorem specialized to parameter-free ($k = 0$) formulas on `HyperNat`. -/
theorem holds_ofSeq_empty_iff {m : ℕ} (φ : L2Formula m 0) (f : Fin m → ℕ → ℕ) :
    φ.Holds (fun i ↦ ofSeq (f i)) Fin.elim0 ↔
      ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), φ.Holds (fun i ↦ f i n) Fin.elim0 := by
  have h1 : (Fin.elim0 : Fin 0 → Set HyperNat) = fun j ↦ internalSet (Fin.elim0 j) :=
    Subsingleton.elim _ _
  have h2 : ∀ n : ℕ, (fun j : Fin 0 ↦ (Fin.elim0 j : ℕ → Set ℕ) n) = Fin.elim0 :=
    fun _ ↦ Subsingleton.elim _ _
  rw [h1, holds_ofSeq_iff]; simp only [h2]

/-- Full induction for all $\mathcal{L}_2^{\mathrm{exp}}$ formulas with internal set parameters
holds in `(HyperNat, HyperNat.InternalSets)`. -/
theorem modelsInduction_internalSets (P : ∀ {m k : ℕ}, L2Formula m k → Prop) :
    ModelsInduction HyperNat InternalSets P := by
  intro m k φ _ v S hS h0 hstep x
  classical
  choose f hf using fun i : Fin m ↦ ofSeq_surjective (v i)
  choose A hA using fun j : Fin k ↦ (mem_internalSets_iff.mp (hS j))
  obtain ⟨g, rfl⟩ := ofSeq_surjective x
  have hv : v = fun i ↦ ofSeq (f i) := funext fun i ↦ (hf i).symm
  have hSv : S = fun j ↦ internalSet (A j) := funext fun j ↦ (hA j).symm
  subst hv; subst hSv
  have h0' : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
      φ.Holds (Fin.snoc (fun i ↦ f i n) 0) (fun j ↦ A j n) :=
    ((holds_ofSeq_iff (φ.substLast .zero) f A).mp
      (by simpa only [L2Formula.holds_substLast, L2Term.eval_zero] using h0)).mono fun _ hn ↦ by
        simpa only [L2Formula.holds_substLast, L2Term.eval_zero] using hn
  let stepSub : Fin (m + 1) → L2Term (m + 1) :=
    Fin.snoc (α := fun _ ↦ L2Term (m + 1)) (fun i : Fin m ↦ .var i.castSucc)
      (.add (.var (Fin.last m)) .one)
  let stepF : L2Formula m k := L2Formula.all (L2Formula.imp φ (φ.substVars stepSub))
  have hstep_ev : ∀ {M : Type} [ExpArith M] (w : Fin m → M) (T : Fin k → Set M),
      stepF.Holds w T ↔
        ∀ a : M, φ.Holds (Fin.snoc w a) T → φ.Holds (Fin.snoc w (a + 1)) T := fun w T ↦ by
    simp only [stepF, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_substVars]
    refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
    have hvec : (fun i : Fin (m + 1) ↦ (stepSub i).eval (Fin.snoc w a)) = Fin.snoc w (a + 1) := by
      ext i; cases i using Fin.lastCases <;> simp [stepSub]
    rw [hvec]
  have hstep' : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
      ∀ a : ℕ, φ.Holds (Fin.snoc (fun i ↦ f i n) a) (fun j ↦ A j n) →
        φ.Holds (Fin.snoc (fun i ↦ f i n) (a + 1)) (fun j ↦ A j n) :=
    ((holds_ofSeq_iff stepF f A).mp ((hstep_ev _ _).mpr hstep)).mono fun _ hn ↦
      (hstep_ev _ _).mp hn
  rw [snoc_ofSeq, holds_ofSeq_iff]
  filter_upwards [h0', hstep'] with n hn0 hns
  rw [snoc_apply_nat]
  induction g n with | zero => exact hn0 | succ t ih => exact hns t ih

/-- `(HyperNat, HyperNat.InternalSets)` satisfies $\mathsf{I}\Sigma^0_n$ for every $n$. -/
theorem modelsISigma_internalSets (n : ℕ) : ModelsISigma n HyperNat InternalSets :=
  modelsInduction_internalSets _

/-- `(HyperNat, ∅)` satisfies $\mathsf{I}\Sigma^0_n$ for every $n$. -/
theorem modelsISigma_empty (n : ℕ) : ModelsISigma n HyperNat ∅ :=
  fun φ hφ v S hS h0 hstep x ↦
    modelsISigma_internalSets n φ hφ v S (fun j ↦ (hS j).elim) h0 hstep x

end HyperNat
end HypernaturalUltrapower

section ElementaryCutModel

private theorem nat_add_self_le_two_pow (n : ℕ) : n + n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n with _ | n
    · decide
    · have h2 : 2 ≤ 2 ^ (n + 1) :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_succ, mul_two]; omega

private theorem nat_mul_self_le_two_pow_two_pow (n : ℕ) : n * n ≤ 2 ^ (2 ^ n) :=
  calc n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (n + n) := (pow_add 2 n n).symm
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (nat_add_self_le_two_pow n)

private theorem hyperNat_add_self_le_exp2 (x : HyperNat) : x + x ≤ ExpArith.exp2 x :=
  Filter.Germ.inductionOn x fun f ↦
    HyperNat.ofSeq_le_iff.mpr (Filter.Eventually.of_forall fun n ↦ nat_add_self_le_two_pow (f n))

private theorem hyperNat_mul_self_le_exp2_exp2 (x : HyperNat) :
    x * x ≤ ExpArith.exp2 (ExpArith.exp2 x) :=
  Filter.Germ.inductionOn x fun f ↦
    HyperNat.ofSeq_le_iff.mpr
      (Filter.Eventually.of_forall fun n ↦ nat_mul_self_le_two_pow_two_pow (f n))

/-- The elementary-closed proper cut of `HyperNat` generated by `HyperNat.omega`. -/
def ElemCut : Type :=
  {x : HyperNat // ∃ k : ℕ, x ≤ ExpArith.iterExp2 k HyperNat.omega}

/-- Definitional unfolding of `ElemCut`. -/
theorem elemCut_def :
    ElemCut = {x : HyperNat // ∃ k : ℕ, x ≤ ExpArith.iterExp2 k HyperNat.omega} := rfl

namespace ElemCut

@[ext] theorem ext {x y : ElemCut} (h : x.val = y.val) : x = y := Subtype.ext h

/-- The cut `ElemCut` is downward-closed in `HyperNat`. -/
theorem mem_of_le {x : ElemCut} {y : HyperNat} (h : y ≤ x.val) :
    ∃ k : ℕ, y ≤ ExpArith.iterExp2 k HyperNat.omega :=
  let ⟨k, hk⟩ := x.property; ⟨k, le_trans h hk⟩

/-- The diagonal nonstandard element $\omega$ viewed inside `ElemCut`. -/
def omega : ElemCut := ⟨HyperNat.omega, 0, le_rfl⟩

/-- Definitional unfolding of `ElemCut.omega`. -/
theorem omega_def : omega = ⟨HyperNat.omega, 0, le_rfl⟩ := rfl

@[simp, grind =] theorem omega_val : omega.val = HyperNat.omega := rfl

/-- Exponential arithmetic structure `ExpArith` on `ElemCut`, inherited from `HyperNat`. -/
instance instExpArithElemCut : ExpArith ElemCut :=
  let _ : Zero ElemCut := ⟨⟨0, 0, zero_le⟩⟩
  let _ : One ElemCut := ⟨⟨1, 0, le_of_lt (by simpa using HyperNat.natCast_lt_omega 1)⟩⟩
  let _ : Add ElemCut := ⟨fun x y ↦ ⟨x.val + y.val, by
    obtain ⟨j, hj⟩ := x.property; obtain ⟨k, hk⟩ := y.property
    exact ⟨max j k + 1, le_trans (add_le_add
      (le_trans hj (ExpArith.iterExp2_le_of_le (le_max_left j k) _))
      (le_trans hk (ExpArith.iterExp2_le_of_le (le_max_right j k) _)))
      (hyperNat_add_self_le_exp2 _)⟩⟩⟩
  let _ : Mul ElemCut := ⟨fun x y ↦ ⟨x.val * y.val, by
    obtain ⟨j, hj⟩ := x.property; obtain ⟨k, hk⟩ := y.property
    exact ⟨max j k + 2, le_trans (mul_le_mul
      (le_trans hj (ExpArith.iterExp2_le_of_le (le_max_left j k) _))
      (le_trans hk (ExpArith.iterExp2_le_of_le (le_max_right j k) _)) zero_le zero_le)
      (hyperNat_mul_self_le_exp2_exp2 _)⟩⟩⟩
  let _ : NatCast ElemCut := ⟨fun n ↦ ⟨(n : HyperNat), 0, le_of_lt (HyperNat.natCast_lt_omega n)⟩⟩
  let _ : CommSemiring ElemCut :=
    { add_assoc a b c := ext (add_assoc a.val b.val c.val)
      zero_add a := ext (zero_add a.val)
      add_zero a := ext (add_zero a.val)
      nsmul := nsmulRec
      add_comm a b := ext (add_comm a.val b.val)
      left_distrib a b c := ext (left_distrib a.val b.val c.val)
      right_distrib a b c := ext (right_distrib a.val b.val c.val)
      zero_mul a := ext (zero_mul a.val)
      mul_zero a := ext (mul_zero a.val)
      mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
      one_mul a := ext (one_mul a.val)
      mul_one a := ext (mul_one a.val)
      npow := npowRec
      mul_comm a b := ext (mul_comm a.val b.val)
      natCast_zero := ext Nat.cast_zero
      natCast_succ n := ext (Nat.cast_succ n) }
  let _ : LinearOrder ElemCut :=
    { le x y := x.val ≤ y.val
      lt x y := x.val < y.val
      le_refl x := le_refl x.val
      le_trans _ _ _ := le_trans
      lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
      le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
      le_total x y := le_total x.val y.val
      toDecidableLE := Classical.decRel _ }
  let _ : IsStrictOrderedRing ElemCut :=
    { add_le_add_left _ _ h c := add_le_add_left (α := HyperNat) h c.val
      le_of_add_le_add_left _ _ _ h := le_of_add_le_add_left (α := HyperNat) h
      zero_le_one := (zero_le_one : (0 : HyperNat) ≤ 1)
      exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
      mul_lt_mul_of_pos_left _ h _ _ hlt := mul_lt_mul_of_pos_left (α := HyperNat) hlt h
      mul_lt_mul_of_pos_right _ h _ _ hlt := mul_lt_mul_of_pos_right (α := HyperNat) hlt h }
  let _ : CanonicallyOrderedAdd ElemCut :=
    { exists_add_of_le {x y} h := by
        obtain ⟨d, hd⟩ := exists_add_of_le (α := HyperNat) h
        exact ⟨⟨d, mem_of_le (by rw [hd]; exact le_add_self)⟩, ext hd⟩
      le_add_self x y := (le_add_self : x.val ≤ y.val + x.val)
      le_self_add x y := (le_self_add : x.val ≤ x.val + y.val) }
  let _ : SuccAddOrder ElemCut :=
    { succ x := x + 1
      le_succ _ := le_self_add
      max_of_succ_le {x} h :=
        absurd (h : x.val + 1 ≤ x.val) (not_le_of_gt (ExpArith.lt_add_one x.val))
      succ_le_of_lt {x y} hlt := ExpArith.add_one_le_iff (M := HyperNat).mpr (hlt : x.val < y.val)
      succ_eq_add_one _ := rfl }
  { toCommSemiring := inferInstance
    toLinearOrder := inferInstance
    toIsStrictOrderedRing := inferInstance
    toCanonicallyOrderedAdd := inferInstance
    toSuccAddOrder := inferInstance
    exp2 x := ⟨ExpArith.exp2 x.val, let ⟨k, hk⟩ := x.property; ⟨k + 1, ExpArith.exp2_mono hk⟩⟩
    exp2_zero := ext ExpArith.exp2_zero
    exp2_succ x := ext (ExpArith.exp2_succ x.val)
    exp2_add x y := ext (ExpArith.exp2_add x.val y.val)
    exp2_mono _ _ h := ExpArith.exp2_mono (M := HyperNat) h
    lt_exp2 x := ExpArith.lt_exp2 x.val }

instance : Inhabited ElemCut := ⟨0⟩

@[simp, grind =] theorem val_zero : (0 : ElemCut).val = 0 := rfl

@[simp, grind =] theorem val_one : (1 : ElemCut).val = 1 := rfl

@[simp, grind =] theorem val_add (x y : ElemCut) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem val_mul (x y : ElemCut) : (x * y).val = x.val * y.val := rfl

@[simp, grind =] theorem val_natCast (n : ℕ) : (n : ElemCut).val = (n : HyperNat) := rfl

@[simp, grind =] theorem val_exp2 (x : ElemCut) : (ExpArith.exp2 x).val = ExpArith.exp2 x.val := rfl

@[simp, grind =] theorem val_le_iff {x y : ElemCut} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp, grind =] theorem val_lt_iff {x y : ElemCut} : x.val < y.val ↔ x < y := Iff.rfl

@[simp, grind =] theorem val_iterExp2 (k : ℕ) (x : ElemCut) :
    (ExpArith.iterExp2 k x).val = ExpArith.iterExp2 k x.val := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- Every standard natural number is strictly below `ElemCut.omega`. -/
theorem natCast_lt_omega (n : ℕ) : (n : ElemCut) < omega := HyperNat.natCast_lt_omega n

/-- Term evaluation commutes with the subtype inclusion `ElemCut → HyperNat`. -/
theorem eval_val {m : ℕ} (t : L2Term m) (v : Fin m → ElemCut) :
    (t.eval v).val = t.eval (fun i ↦ (v i).val) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp only [L2Term.eval_add, val_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [L2Term.eval_mul, val_mul, ih₁, ih₂]
  | exp2 _ ih => simp only [L2Term.eval_exp2, val_exp2, ih]

private theorem snoc_val {m : ℕ} (v : Fin m → ElemCut) (x : ElemCut) :
    (fun i : Fin (m + 1) ↦ (Fin.snoc (α := fun _ ↦ ElemCut) v x i).val) =
      Fin.snoc (fun i ↦ (v i).val) x.val := by
  ext i; cases i using Fin.lastCases <;> simp

private theorem holds_isSigma0_iff_aux {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0)
    (hk : k = 0) (v : Fin m → ElemCut) :
    φ.Holds v (hk ▸ Fin.elim0) ↔ φ.Holds (fun i ↦ (v i).val) (hk ▸ Fin.elim0) := by
  induction hφ with
  | falsum => exact Iff.rfl
  | eq _ _ => simp only [L2Formula.holds_eq, ← eval_val]; exact Subtype.ext_iff
  | le _ _ => simp only [L2Formula.holds_le, ← eval_val, val_le_iff]
  | mem j _ => exact Fin.elim0 (hk ▸ j)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hk v) (ih₂ hk v)
  | bdAllLe b _ ih =>
    simp only [L2Formula.holds_bdAllLe, ← eval_val]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · let y' : ElemCut := ⟨y, mem_of_le hy⟩
      have h' := (ih hk (Fin.snoc v y')).mp (h y' hy)
      rwa [snoc_val] at h'
    · have h' := h y.val hy; rw [← snoc_val] at h'; exact (ih hk (Fin.snoc v y)).mpr h'
  | bdExLe b _ ih =>
    simp only [L2Formula.holds_bdExLe, ← eval_val]
    refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨y.val, hy, ?_⟩, fun ⟨y, hy, h⟩ ↦ ?_⟩
    · rw [← snoc_val]; exact (ih hk (Fin.snoc v y)).mp h
    · let y' : ElemCut := ⟨y, mem_of_le hy⟩
      exact ⟨y', hy, (ih hk (Fin.snoc v y')).mpr (by rwa [snoc_val])⟩

/-- **$\Sigma^0_0$-absoluteness** between the initial segment `ElemCut` and `HyperNat`. -/
theorem holds_isSigma0_iff {m : ℕ} {φ : L2Formula m 0} (hφ : φ.IsSigma0)
    (v : Fin m → ElemCut) :
    φ.Holds v Fin.elim0 ↔ φ.Holds (fun i ↦ (v i).val) Fin.elim0 :=
  holds_isSigma0_iff_aux hφ rfl v

/-- `ElemCut` satisfies parameter-free $\Sigma^0_0$-induction ($\mathsf{EFA}$). -/
theorem modelsISigma0_empty : ModelsISigma 0 ElemCut ∅ := by
  intro m k φ hφ v S hS h0 hstep a
  cases k with
  | succ _ => exact (hS 0).elim
  | zero =>
    have hS0 : S = Fin.elim0 := Subsingleton.elim _ _; subst hS0
    by_contra hna
    have hna' : φ.not.Holds (Fin.snoc (fun i ↦ (v i).val) a.val) Fin.elim0 := by
      rw [L2Formula.holds_not, ← snoc_val, ← holds_isSigma0_iff hφ]; exact hna
    obtain ⟨x, hx, hmin⟩ := exists_least_sigma0 (HyperNat.modelsISigma_empty 0) φ.not hφ.not
      (fun i ↦ (v i).val) Fin.elim0 (fun j ↦ Fin.elim0 j) ⟨a.val, hna'⟩
    have hxa : x ≤ a.val := by by_contra hgt; exact hmin a.val (not_le.mp hgt) hna'
    let x' : ElemCut := ⟨x, mem_of_le hxa⟩
    have hnx' : ¬ φ.Holds (Fin.snoc v x') Fin.elim0 := by
      rw [holds_isSigma0_iff hφ, snoc_val]; exact hx
    have hxpos : 0 < x' := lt_of_le_of_ne zero_le fun h0x ↦ hnx' (h0x ▸ h0)
    obtain ⟨y, hy⟩ := exists_add_of_le (show (1 : ElemCut) ≤ x' by
      simpa using ExpArith.add_one_le_iff.mpr hxpos)
    have hxy : x' = y + 1 := hy.trans (add_comm 1 y)
    have hyx : y.val < x := by
      have : y < x' := hxy ▸ ExpArith.lt_add_one y
      exact this
    have hφy : φ.Holds (Fin.snoc v y) Fin.elim0 := by
      rw [holds_isSigma0_iff hφ, snoc_val]
      simpa only [L2Formula.holds_not, not_not] using hmin y.val hyx
    exact hnx' (hxy ▸ hstep y hφy)

/-- `ElemCut` satisfies parameter-free $\Sigma^0_1$-bounding ($\mathsf{B}\Sigma^0_1$). -/
theorem modelsBSigma1_empty : ModelsBSigma 1 ElemCut ∅ := by
  intro m k φ hφ v S hS a hall
  cases k with
  | succ _ => exact (hS 0).elim
  | zero =>
    have hS0 : S = Fin.elim0 := Subsingleton.elim _ _; subst hS0
    rcases eq_or_lt_of_le (zero_le : (0 : ElemCut) ≤ a) with ha0 | hapos
    · exact ⟨0, fun x hx ↦ absurd (ha0 ▸ hx) (not_lt_of_ge zero_le)⟩
    obtain ⟨θ, hθ, hθiff⟩ := exists_single_ex_of_isSigma1 modelsISigma0_empty hφ
    let ρ : Fin (m + 3) → Fin (m + 4) :=
      Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last m).castSucc.castSucc.castSucc) (Fin.last (m + 2)).castSucc) (Fin.last (m + 3))
    let θ' : L2Formula (m + 2) 0 :=
      L2Formula.bdExLe (.var (Fin.last (m + 1)))
        (L2Formula.bdExLe (.var (Fin.last (m + 1)).castSucc) (θ.renameVars ρ))
    have hθ' : θ'.IsSigma0 := .bdExLe _ (.bdExLe _ (hθ.renameVars ρ))
    have hθ'_eval : ∀ {M : Type} [ExpArith M] (w : Fin m → M) (x z : M),
        θ'.Holds (Fin.snoc (Fin.snoc w x) z) Fin.elim0 ↔
          ∃ y ≤ z, ∃ p ≤ z, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc w x) y) p) Fin.elim0 := by
      intro M _ w x z
      simp only [θ', L2Formula.holds_bdExLe, L2Formula.holds_renameVars, L2Term.eval_var,
        Fin.snoc_last, Fin.snoc_castSucc]
      refine exists_congr fun y ↦ and_congr_right fun _ ↦
        exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
      have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc w x) z) y) p ∘ ρ) =
          Fin.snoc (Fin.snoc (Fin.snoc w x) y) p := by
        ext j; cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j => cases j using Fin.lastCases with
          | last => simp [ρ]
          | cast j => cases j using Fin.lastCases <;> simp [ρ]
      rw [hvec]
    have hall' : ∀ x < a, ∃ z : ElemCut, θ'.Holds (Fin.snoc (Fin.snoc v x) z) Fin.elim0 := by
      intro x hxa; obtain ⟨y, hy⟩ := hall x hxa; obtain ⟨p, hp⟩ := (hθiff _ Fin.elim0).mp hy
      exact ⟨y + p, (hθ'_eval v x (y + p)).mpr ⟨y, le_self_add, p, le_add_self, hp⟩⟩
    classical
    choose f hf using fun i : Fin m ↦ HyperNat.ofSeq_surjective (v i).val
    obtain ⟨fa, hfa⟩ := HyperNat.ofSeq_surjective a.val
    have hvf : (fun i : Fin m ↦ (v i).val) = fun i ↦ HyperNat.ofSeq (f i) :=
      funext fun i ↦ (hf i).symm
    have hfa_pos : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), 0 < fa n :=
      HyperNat.ofSeq_lt_iff.mp (show HyperNat.ofSeq (fun _ ↦ 0) < HyperNat.ofSeq fa from by
        rw [HyperNat.ofSeq_zero, hfa]; exact hapos)
    let τ : Fin (m + 2) → Fin (m + 3) :=
      Fin.snoc (Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc)
        (Fin.last (m + 1)).castSucc) (Fin.last (m + 2))
    let ψ : L2Formula (m + 1) 0 := L2Formula.bdAllLt (.var (Fin.last m)) (θ'.renameVars τ).ex
    have hψ_eval : ∀ {M : Type} [ExpArith M] (w : Fin m → M) (b : M),
        ψ.Holds (Fin.snoc w b) Fin.elim0 ↔
          ∀ x < b, ∃ z : M, θ'.Holds (Fin.snoc (Fin.snoc w x) z) Fin.elim0 := fun w b ↦ by
      simp only [ψ, L2Formula.holds_bdAllLt, L2Formula.holds_ex, L2Formula.holds_renameVars,
        L2Term.eval_var, Fin.snoc_last]
      refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ exists_congr fun z ↦ ?_
      have hvec : (Fin.snoc (Fin.snoc (Fin.snoc w b) x) z ∘ τ) = Fin.snoc (Fin.snoc w x) z := by
        ext j; cases j using Fin.lastCases with
        | last => simp [τ]
        | cast j => cases j using Fin.lastCases <;> simp [τ]
      rw [hvec]
    have hψ_hyper : ψ.Holds (fun i ↦ HyperNat.ofSeq (Fin.snoc (α := fun _ ↦ ℕ → ℕ) f fa i))
        Fin.elim0 := by
      rw [← HyperNat.snoc_ofSeq, hψ_eval]
      intro x hx; have hxa : x < a.val := hfa ▸ hx
      let x' : ElemCut := ⟨x, mem_of_le hxa.le⟩
      obtain ⟨z, hz⟩ := hall' x' hxa
      rw [holds_isSigma0_iff hθ', snoc_val, snoc_val, hvf] at hz; exact ⟨z.val, hz⟩
    have hall_nat : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        ∀ x < fa n, ∃ z : ℕ, θ'.Holds (Fin.snoc (Fin.snoc (fun i ↦ f i n) x) z) Fin.elim0 :=
      ((HyperNat.holds_ofSeq_empty_iff ψ (Fin.snoc (α := fun _ ↦ ℕ → ℕ) f fa)).mp hψ_hyper).mono
        fun n hn ↦ by rw [HyperNat.snoc_apply_nat, hψ_eval] at hn; exact hn
    let P : ℕ → ℕ → ℕ → Prop := fun n x z ↦
      θ'.Holds (Fin.snoc (Fin.snoc (fun i ↦ f i n) x) z) Fin.elim0
    let μ : ℕ → ℕ → ℕ := fun n x ↦ if h : ∃ z, P n x z then Nat.find h else 0
    have hex_max : ∀ n, 0 < fa n → (∀ x < fa n, ∃ z, P n x z) →
        ∃ x₀ < fa n, (∀ z < μ n x₀, ¬ P n x₀ z) ∧ (∀ x < fa n, ∃ z ≤ μ n x₀, P n x z) := by
      intro n hpos htot
      obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image (Finset.range (fa n)) (μ n)
        (Finset.nonempty_range_iff.mpr hpos.ne')
      have hx₀_lt : x₀ < fa n := Finset.mem_range.mp hx₀
      refine ⟨x₀, hx₀_lt, fun z hz ↦ ?_, fun x hx ↦ ⟨μ n x, hmax x (Finset.mem_range.mpr hx), ?_⟩⟩
      · simp only [μ, dite_eq_left (htot x₀ hx₀_lt)] at hz; exact Nat.find_min (htot x₀ hx₀_lt) hz
      · simp only [μ, dite_eq_left (htot x hx)]; exact Nat.find_spec (htot x hx)
    let x₀Seq : ℕ → ℕ := fun n ↦
      if h : 0 < fa n ∧ ∀ x < fa n, ∃ z, P n x z then Classical.choose (hex_max n h.1 h.2) else 0
    let z₀Seq : ℕ → ℕ := fun n ↦ μ n (x₀Seq n)
    have hprop : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        x₀Seq n < fa n ∧ (∀ z < z₀Seq n, ¬ P n (x₀Seq n) z) ∧
          (∀ x < fa n, ∃ z ≤ z₀Seq n, P n x z) := by
      filter_upwards [hfa_pos, hall_nat] with n hpos htot
      have h : 0 < fa n ∧ ∀ x < fa n, ∃ z, P n x z := ⟨hpos, htot⟩
      simpa only [x₀Seq, z₀Seq, dite_eq_left h] using
        Classical.choose_spec (hex_max n hpos htot)
    let X₀ : HyperNat := HyperNat.ofSeq x₀Seq
    let Z₀ : HyperNat := HyperNat.ofSeq z₀Seq
    have hX₀_lt : X₀ < a.val := hfa.symm ▸ HyperNat.ofSeq_lt_iff.mpr (hprop.mono fun _ h ↦ h.1)
    let X₀' : ElemCut := ⟨X₀, mem_of_le hX₀_lt.le⟩
    obtain ⟨w, hw⟩ := hall' X₀' hX₀_lt
    obtain ⟨fw, hfw⟩ := HyperNat.ofSeq_surjective w.val
    have hZ₀_le : Z₀ ≤ w.val := by
      by_contra hnot
      have hlt_ev : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), fw n < z₀Seq n :=
        HyperNat.ofSeq_lt_iff.mp (hfw.symm ▸ not_le.mp hnot)
      let fSeq : Fin (m + 2) → ℕ → ℕ :=
        Fin.snoc (α := fun _ ↦ ℕ → ℕ) (Fin.snoc (α := fun _ ↦ ℕ → ℕ) f x₀Seq) fw
      have hw_hyper : θ'.Holds (fun i ↦ HyperNat.ofSeq (fSeq i)) Fin.elim0 := by
        rw [← HyperNat.snoc_ofSeq, ← HyperNat.snoc_ofSeq, hfw]
        rw [holds_isSigma0_iff hθ', snoc_val, snoc_val, hvf] at hw; exact hw
      have hw_ev : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), P n (x₀Seq n) (fw n) :=
        ((HyperNat.holds_ofSeq_empty_iff θ' fSeq).mp hw_hyper).mono fun _ hn ↦ by
          rwa [HyperNat.snoc_apply_nat, HyperNat.snoc_apply_nat] at hn
      obtain ⟨n, h1, h2, h3⟩ := (hprop.and (hlt_ev.and hw_ev)).exists
      exact h1.2.1 (fw n) h2 h3
    let Z₀' : ElemCut := ⟨Z₀, mem_of_le hZ₀_le⟩
    refine ⟨Z₀' + 1, fun x hxa ↦ ?_⟩
    obtain ⟨fx, hfx⟩ := HyperNat.ofSeq_surjective x.val
    have hfx_lt : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), fx n < fa n :=
      HyperNat.ofSeq_lt_iff.mp (hfx.symm ▸ hfa.symm ▸ hxa)
    let gz : ℕ → ℕ := fun n ↦
      if h : ∃ z ≤ z₀Seq n, P n (fx n) z then Classical.choose h else 0
    have hgz : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), gz n ≤ z₀Seq n ∧ P n (fx n) (gz n) := by
      filter_upwards [hprop, hfx_lt] with n hn hx
      simpa only [gz, dite_eq_left (hn.2.2 (fx n) hx)] using
        Classical.choose_spec (hn.2.2 (fx n) hx)
    have hZZ₀ : HyperNat.ofSeq gz ≤ Z₀ := HyperNat.ofSeq_le_iff.mpr (hgz.mono fun _ h ↦ h.1)
    let Z' : ElemCut := ⟨HyperNat.ofSeq gz, mem_of_le (le_trans hZZ₀ hZ₀_le)⟩
    have hZ'_holds : θ'.Holds (Fin.snoc (Fin.snoc v x) Z') Fin.elim0 := by
      rw [holds_isSigma0_iff hθ', snoc_val, snoc_val, hvf, ← hfx]
      change θ'.Holds (Fin.snoc (Fin.snoc (fun i ↦ HyperNat.ofSeq (f i)) (HyperNat.ofSeq fx))
        (HyperNat.ofSeq gz)) Fin.elim0
      rw [HyperNat.snoc_ofSeq, HyperNat.snoc_ofSeq, HyperNat.holds_ofSeq_empty_iff]
      exact hgz.mono fun _ hn ↦ by
        rw [HyperNat.snoc_apply_nat, HyperNat.snoc_apply_nat]; exact hn.2
    obtain ⟨y, hyZ, p, _, hp⟩ := (hθ'_eval v x Z').mp hZ'_holds
    exact ⟨y, ExpArith.lt_add_one_iff.mpr (le_trans hyZ hZZ₀), (hθiff _ Fin.elim0).mpr ⟨p, hp⟩⟩

end ElemCut
end ElementaryCutModel

section RCA0StarModel
namespace ElemCut

/-- The second-order family of $\Delta^0_1$-definable subsets of `ElemCut` (with first-order
parameters from `ElemCut`). -/
def Delta1Def : Set (Set ElemCut) :=
  {X : Set ElemCut |
    ∃ (m : ℕ) (φ ψ : L2Formula (m + 1) 0) (v : Fin m → ElemCut),
      φ.IsSigma 1 ∧ ψ.IsPi 1 ∧
      (∀ x : ElemCut, x ∈ X ↔ φ.Holds (Fin.snoc v x) Fin.elim0) ∧
      (∀ x : ElemCut, x ∈ X ↔ ψ.Holds (Fin.snoc v x) Fin.elim0)}

/-- Definitional unfolding of `ElemCut.Delta1Def`. -/
theorem delta1Def_def :
    Delta1Def = {X : Set ElemCut |
      ∃ (m : ℕ) (φ ψ : L2Formula (m + 1) 0) (v : Fin m → ElemCut),
        φ.IsSigma 1 ∧ ψ.IsPi 1 ∧
        (∀ x : ElemCut, x ∈ X ↔ φ.Holds (Fin.snoc v x) Fin.elim0) ∧
        (∀ x : ElemCut, x ∈ X ↔ ψ.Holds (Fin.snoc v x) Fin.elim0)} := rfl

@[simp, grind =] theorem mem_delta1Def_iff {X : Set ElemCut} :
    X ∈ Delta1Def ↔
      ∃ (m : ℕ) (φ ψ : L2Formula (m + 1) 0) (v : Fin m → ElemCut),
        φ.IsSigma 1 ∧ ψ.IsPi 1 ∧
        (∀ x : ElemCut, x ∈ X ↔ φ.Holds (Fin.snoc v x) Fin.elim0) ∧
        (∀ x : ElemCut, x ∈ X ↔ ψ.Holds (Fin.snoc v x) Fin.elim0) := Iff.rfl

private def appendLeftMap (p₁ p₂ m : ℕ) : Fin (p₁ + m) → Fin ((p₁ + p₂) + m) :=
  Fin.addCases (fun i ↦ Fin.castAdd m (Fin.castAdd p₂ i)) (fun j ↦ Fin.natAdd (p₁ + p₂) j)

private def appendRightMap (p₁ p₂ m : ℕ) : Fin (p₂ + m) → Fin ((p₁ + p₂) + m) :=
  Fin.addCases (fun i ↦ Fin.castAdd m (Fin.natAdd p₁ i)) (fun j ↦ Fin.natAdd (p₁ + p₂) j)

private def liftFinMap {a b : ℕ} (ρ : Fin a → Fin b) : Fin (a + 1) → Fin (b + 1) :=
  Fin.snoc (fun i ↦ (ρ i).castSucc) (Fin.last b)

private theorem append_comp_appendLeftMap {p₁ p₂ m : ℕ}
    (w₁ : Fin p₁ → ElemCut) (w₂ : Fin p₂ → ElemCut) (v : Fin m → ElemCut) :
    (Fin.append (Fin.append w₁ w₂) v ∘ appendLeftMap p₁ p₂ m) = Fin.append w₁ v := by
  ext i; cases i using Fin.addCases <;> simp [appendLeftMap]

private theorem append_comp_appendRightMap {p₁ p₂ m : ℕ}
    (w₁ : Fin p₁ → ElemCut) (w₂ : Fin p₂ → ElemCut) (v : Fin m → ElemCut) :
    (Fin.append (Fin.append w₁ w₂) v ∘ appendRightMap p₁ p₂ m) = Fin.append w₂ v := by
  ext i; cases i using Fin.addCases <;> simp [appendRightMap]

private theorem snoc_comp_liftFinMap {a b : ℕ} (ρ : Fin a → Fin b)
    (u : Fin b → ElemCut) (y : ElemCut) :
    (Fin.snoc u y ∘ liftFinMap ρ) = Fin.snoc (u ∘ ρ) y := by
  ext i; cases i using Fin.lastCases <;> simp [liftFinMap]

private def IsSigma1Def0 {m : ℕ} (R : (Fin m → ElemCut) → Prop) : Prop :=
  ∃ (p : ℕ) (w : Fin p → ElemCut) (θ : L2Formula (p + m + 1) 0), θ.IsSigma0 ∧
    ∀ v : Fin m → ElemCut, R v ↔ ∃ y : ElemCut, θ.Holds (Fin.snoc (Fin.append w v) y) Fin.elim0

private def IsPi1Def0 {m : ℕ} (R : (Fin m → ElemCut) → Prop) : Prop :=
  ∃ (p : ℕ) (w : Fin p → ElemCut) (θ : L2Formula (p + m + 1) 0), θ.IsSigma0 ∧
    ∀ v : Fin m → ElemCut, R v ↔ ∀ y : ElemCut, θ.Holds (Fin.snoc (Fin.append w v) y) Fin.elim0

private theorem isSigma1Def0_not_iff {m : ℕ} {R : (Fin m → ElemCut) → Prop} :
    IsSigma1Def0 (fun v ↦ ¬ R v) ↔ IsPi1Def0 R := by
  refine ⟨fun ⟨p, w, θ, hθ, hiff⟩ ↦ ⟨p, w, θ.not, hθ.not, fun v ↦ ?_⟩,
    fun ⟨p, w, θ, hθ, hiff⟩ ↦ ⟨p, w, θ.not, hθ.not, fun v ↦ by
      simp only [L2Formula.holds_not, hiff, not_forall]⟩⟩
  simp only [L2Formula.holds_not]
  exact ⟨fun hr y hy ↦ ((hiff v).mpr ⟨y, hy⟩) hr, fun hall ↦ by
    by_contra hnr; obtain ⟨y, hy⟩ := (hiff v).mp hnr; exact hall y hy⟩

private theorem isPi1Def0_not_iff {m : ℕ} {R : (Fin m → ElemCut) → Prop} :
    IsPi1Def0 (fun v ↦ ¬ R v) ↔ IsSigma1Def0 R := by
  have h := isSigma1Def0_not_iff (R := fun v ↦ ¬ R v)
  simp only [not_not] at h; exact h.symm

private theorem isSigma1Def0_of_sigma0 {m : ℕ} {φ : L2Formula m 0} (hφ : φ.IsSigma0) :
    IsSigma1Def0 (fun v ↦ φ.Holds v Fin.elim0) := by
  let ρ : Fin m → Fin (0 + m + 1) := fun i ↦ (Fin.natAdd 0 i).castSucc
  refine ⟨0, Fin.elim0, φ.renameVars ρ, hφ.renameVars ρ, fun v ↦ ?_⟩
  have hvec : ∀ y : ElemCut, (Fin.snoc (Fin.append Fin.elim0 v) y ∘ ρ) = v :=
    fun y ↦ by ext i; simp [ρ]
  simp only [L2Formula.holds_renameVars, hvec]; exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩

private theorem isPi1Def0_of_sigma0 {m : ℕ} {φ : L2Formula m 0} (hφ : φ.IsSigma0) :
    IsPi1Def0 (fun v ↦ φ.Holds v Fin.elim0) :=
  isSigma1Def0_not_iff.mp (isSigma1Def0_of_sigma0 hφ.not)

private theorem isSigma1Def0_or {m : ℕ} {R₁ R₂ : (Fin m → ElemCut) → Prop}
    (h₁ : IsSigma1Def0 R₁) (h₂ : IsSigma1Def0 R₂) : IsSigma1Def0 (fun v ↦ R₁ v ∨ R₂ v) := by
  obtain ⟨p₁, w₁, θ₁, hθ₁, hiff₁⟩ := h₁; obtain ⟨p₂, w₂, θ₂, hθ₂, hiff₂⟩ := h₂
  let ρ₁ := liftFinMap (appendLeftMap p₁ p₂ m); let ρ₂ := liftFinMap (appendRightMap p₁ p₂ m)
  refine ⟨p₁ + p₂, Fin.append w₁ w₂, (θ₁.renameVars ρ₁).or (θ₂.renameVars ρ₂),
    (hθ₁.renameVars ρ₁).or (hθ₂.renameVars ρ₂), fun v ↦ ?_⟩
  simp only [L2Formula.holds_or, L2Formula.holds_renameVars, ρ₁, ρ₂, snoc_comp_liftFinMap,
    append_comp_appendLeftMap, append_comp_appendRightMap, hiff₁, hiff₂, exists_or]

private theorem isSigma1Def0_and {m : ℕ} {R₁ R₂ : (Fin m → ElemCut) → Prop}
    (h₁ : IsSigma1Def0 R₁) (h₂ : IsSigma1Def0 R₂) : IsSigma1Def0 (fun v ↦ R₁ v ∧ R₂ v) := by
  obtain ⟨p₁, w₁, θ₁, hθ₁, hiff₁⟩ := h₁; obtain ⟨p₂, w₂, θ₂, hθ₂, hiff₂⟩ := h₂
  let ρ₁ := liftFinMap (Fin.castSucc ∘ appendLeftMap p₁ p₂ m)
  let ρ₂ := liftFinMap (Fin.castSucc ∘ appendRightMap p₁ p₂ m)
  let θ : L2Formula ((p₁ + p₂) + m + 1) 0 :=
    (L2Formula.bdExLe (.var (Fin.last ((p₁ + p₂) + m))) (θ₁.renameVars ρ₁)).and
      (L2Formula.bdExLe (.var (Fin.last ((p₁ + p₂) + m))) (θ₂.renameVars ρ₂))
  refine ⟨p₁ + p₂, Fin.append w₁ w₂, θ,
    (L2Formula.IsSigma0.bdExLe _ (hθ₁.renameVars ρ₁)).and
      (L2Formula.IsSigma0.bdExLe _ (hθ₂.renameVars ρ₂)), fun v ↦ ?_⟩
  have h1 : ∀ z y : ElemCut,
      (Fin.snoc (Fin.snoc (Fin.append (Fin.append w₁ w₂) v) z) y ∘ ρ₁) =
        Fin.snoc (Fin.append w₁ v) y := fun z y ↦ by
    rw [snoc_comp_liftFinMap]; congr 1; funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
    exact congrFun (append_comp_appendLeftMap w₁ w₂ v) i
  have h2 : ∀ z y : ElemCut,
      (Fin.snoc (Fin.snoc (Fin.append (Fin.append w₁ w₂) v) z) y ∘ ρ₂) =
        Fin.snoc (Fin.append w₂ v) y := fun z y ↦ by
    rw [snoc_comp_liftFinMap]; congr 1; funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
    exact congrFun (append_comp_appendRightMap w₁ w₂ v) i
  simp only [θ, L2Formula.holds_and, L2Formula.holds_bdExLe, L2Formula.holds_renameVars,
    L2Term.eval_var, Fin.snoc_last, h1, h2, hiff₁, hiff₂]
  exact ⟨fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ⟨y₁ + y₂, ⟨y₁, le_self_add, hy₁⟩, ⟨y₂, le_add_self, hy₂⟩⟩,
    fun ⟨_, ⟨y₁, _, hy₁⟩, ⟨y₂, _, hy₂⟩⟩ ↦ ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩⟩

private theorem isPi1Def0_or {m : ℕ} {R₁ R₂ : (Fin m → ElemCut) → Prop}
    (h₁ : IsPi1Def0 R₁) (h₂ : IsPi1Def0 R₂) : IsPi1Def0 (fun v ↦ R₁ v ∨ R₂ v) := by
  have h := isSigma1Def0_and (isSigma1Def0_not_iff.mpr h₁) (isSigma1Def0_not_iff.mpr h₂)
  have h' : (fun v ↦ ¬ (R₁ v ∨ R₂ v)) = fun v ↦ ¬ R₁ v ∧ ¬ R₂ v := by ext v; tauto
  exact isSigma1Def0_not_iff.mp (h'.symm ▸ h)

private theorem isSigma1Def0_bdAllLe {m : ℕ} (b : L2Term m)
    {R : (Fin (m + 1) → ElemCut) → Prop} (hR : IsSigma1Def0 R) :
    IsSigma1Def0 (fun v ↦ ∀ x ≤ b.eval v, R (Fin.snoc v x)) := by
  obtain ⟨p, w, θ, hθ, hiff⟩ := hR
  let ρ : Fin (p + (m + 1) + 1) → Fin (p + m + 3) :=
    liftFinMap (liftFinMap (fun i : Fin (p + m) ↦ i.castSucc))
  let b' : L2Term (p + m + 1) := (b.rename (Fin.natAdd p)).lift
  let γ : L2Formula (p + m + 1) 0 :=
    L2Formula.bdAllLe b' (L2Formula.bdExLt (.var (Fin.last (p + m)).castSucc) (θ.renameVars ρ))
  refine ⟨p, w, γ, .bdAllLe _ (.bdExLt _ (hθ.renameVars ρ)), fun v ↦ ?_⟩
  have hb' : ∀ B : ElemCut, b'.eval (Fin.snoc (Fin.append w v) B) = b.eval v := fun B ↦ by
    simp only [b', L2Term.eval_lift, L2Term.eval_rename]; exact b.eval_congr fun i ↦ by simp
  have hvec : ∀ B x y : ElemCut,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.append w v) B) x) y ∘ ρ) =
        Fin.snoc (Fin.append w (Fin.snoc v x)) y := fun B x y ↦ by
    rw [snoc_comp_liftFinMap, snoc_comp_liftFinMap, Fin.append_snoc]; congr 2; ext i; simp
  simp only [γ, L2Formula.holds_bdAllLe, L2Formula.holds_bdExLt, L2Formula.holds_renameVars,
    L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc, hb', hvec]
  refine ⟨fun hall ↦ ?_, fun ⟨_, hB⟩ x hx ↦ let ⟨y, _, hy⟩ := hB x hx; (hiff _).mpr ⟨y, hy⟩⟩
  have hall_lt : ∀ x < b.eval v + 1,
      ∃ y : ElemCut, θ.Holds (Fin.snoc (Fin.snoc (Fin.append w v) x) y) Fin.elim0 := fun x hx ↦ by
    have h := (hiff (Fin.snoc v x)).mp (hall x (ExpArith.lt_add_one_iff.mp hx))
    rwa [Fin.append_snoc] at h
  obtain ⟨B, hB⟩ := modelsBSigma1_empty θ (L2Formula.IsSigma.of_isSigma0 hθ)
    (Fin.append w v) Fin.elim0 (fun j ↦ Fin.elim0 j) (b.eval v + 1) hall_lt
  exact ⟨B, fun x hx ↦ let ⟨y, hyB, hy⟩ := hB x (ExpArith.lt_add_one_iff.mpr hx)
    ⟨y, hyB, by rwa [Fin.append_snoc]⟩⟩

private theorem isPi1Def0_bdAllLe {m : ℕ} (b : L2Term m)
    {R : (Fin (m + 1) → ElemCut) → Prop} (hR : IsPi1Def0 R) :
    IsPi1Def0 (fun v ↦ ∀ x ≤ b.eval v, R (Fin.snoc v x)) := by
  obtain ⟨p, w, θ, hθ, hiff⟩ := hR
  let ρ : Fin (p + (m + 1) + 1) → Fin (p + m + 2) :=
    Fin.snoc (Fin.snoc (fun i : Fin (p + m) ↦ i.castSucc.castSucc)
      (Fin.last (p + m + 1))) (Fin.last (p + m)).castSucc
  let b' : L2Term (p + m + 1) := (b.rename (Fin.natAdd p)).lift
  let γ : L2Formula (p + m + 1) 0 := L2Formula.bdAllLe b' (θ.renameVars ρ)
  refine ⟨p, w, γ, .bdAllLe _ (hθ.renameVars ρ), fun v ↦ ?_⟩
  have hb' : ∀ y : ElemCut, b'.eval (Fin.snoc (Fin.append w v) y) = b.eval v := fun y ↦ by
    simp only [b', L2Term.eval_lift, L2Term.eval_rename]; exact b.eval_congr fun i ↦ by simp
  have hvec : ∀ y x : ElemCut,
      (Fin.snoc (Fin.snoc (Fin.append w v) y) x ∘ ρ) =
        Fin.snoc (Fin.append w (Fin.snoc v x)) y := fun y x ↦ by
    ext i; cases i using Fin.lastCases with
    | last => simp [ρ]
    | cast i => cases i using Fin.lastCases <;> simp [ρ, Fin.append_snoc]
  simp only [γ, L2Formula.holds_bdAllLe, L2Formula.holds_renameVars, hb', hvec, hiff]
  exact ⟨fun h y x hx ↦ h x hx y, fun h x hx y ↦ h y x hx⟩

private theorem isSigma1Def0_bdExLe {m : ℕ} (b : L2Term m)
    {R : (Fin (m + 1) → ElemCut) → Prop} (hR : IsSigma1Def0 R) :
    IsSigma1Def0 (fun v ↦ ∃ x ≤ b.eval v, R (Fin.snoc v x)) := by
  have h := isPi1Def0_bdAllLe b (isPi1Def0_not_iff.mpr hR)
  have h' : (fun v ↦ ¬ (∀ x ≤ b.eval v, ¬ R (Fin.snoc v x))) =
      fun v ↦ ∃ x ≤ b.eval v, R (Fin.snoc v x) := by ext v; push Not; rfl
  exact h' ▸ isSigma1Def0_not_iff.mpr h

private theorem isPi1Def0_bdExLe {m : ℕ} (b : L2Term m)
    {R : (Fin (m + 1) → ElemCut) → Prop} (hR : IsPi1Def0 R) :
    IsPi1Def0 (fun v ↦ ∃ x ≤ b.eval v, R (Fin.snoc v x)) := by
  have h := isSigma1Def0_bdAllLe b (isSigma1Def0_not_iff.mpr hR)
  have h' : (fun v ↦ ¬ (∀ x ≤ b.eval v, ¬ R (Fin.snoc v x))) =
      fun v ↦ ∃ x ≤ b.eval v, R (Fin.snoc v x) := by ext v; push Not; rfl
  exact h' ▸ isPi1Def0_not_iff.mpr h

private theorem isSigma1Def0_ex {m : ℕ} {R : (Fin (m + 1) → ElemCut) → Prop}
    (hR : IsSigma1Def0 R) : IsSigma1Def0 (fun v ↦ ∃ x : ElemCut, R (Fin.snoc v x)) := by
  obtain ⟨p, w, θ, hθ, hiff⟩ := hR
  let ρ : Fin (p + (m + 1) + 1) → Fin (p + m + 3) :=
    liftFinMap (liftFinMap (fun i : Fin (p + m) ↦ i.castSucc))
  let γ : L2Formula (p + m + 1) 0 :=
    L2Formula.bdExLe (.var (Fin.last (p + m)))
      (L2Formula.bdExLe (.var (Fin.last (p + m)).castSucc) (θ.renameVars ρ))
  refine ⟨p, w, γ, .bdExLe _ (.bdExLe _ (hθ.renameVars ρ)), fun v ↦ ?_⟩
  have hvec : ∀ z x y : ElemCut,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.append w v) z) x) y ∘ ρ) =
        Fin.snoc (Fin.append w (Fin.snoc v x)) y := fun z x y ↦ by
    rw [snoc_comp_liftFinMap, snoc_comp_liftFinMap, Fin.append_snoc]; congr 2; ext i; simp
  simp only [γ, L2Formula.holds_bdExLe, L2Formula.holds_renameVars, L2Term.eval_var,
    Fin.snoc_last, Fin.snoc_castSucc, hvec, hiff]
  exact ⟨fun ⟨x, y, hxy⟩ ↦ ⟨x + y, x, le_self_add, y, le_add_self, hxy⟩,
    fun ⟨_, x, _, y, _, hxy⟩ ↦ ⟨x, y, hxy⟩⟩

private theorem isPi1Def0_all {m : ℕ} {R : (Fin (m + 1) → ElemCut) → Prop}
    (hR : IsPi1Def0 R) : IsPi1Def0 (fun v ↦ ∀ x : ElemCut, R (Fin.snoc v x)) := by
  have h := isSigma1Def0_ex (isSigma1Def0_not_iff.mpr hR)
  have h' : (fun v ↦ ¬ (∃ x : ElemCut, ¬ R (Fin.snoc v x))) =
      fun v ↦ ∀ x : ElemCut, R (Fin.snoc v x) := by ext v; push Not; rfl
  exact h' ▸ isPi1Def0_not_iff.mpr h

private theorem isSigma1Def0_and_isPi1Def0_mem {m : ℕ} (t : L2Term m)
    {X : Set ElemCut} (hX : X ∈ Delta1Def) :
    IsSigma1Def0 (fun v ↦ t.eval v ∈ X) ∧ IsPi1Def0 (fun v ↦ t.eval v ∈ X) := by
  obtain ⟨p, φ, ψ, w, hφ, hψ, hφiff, hψiff⟩ := hX
  obtain ⟨θS, hθS, hθSiff⟩ := exists_single_ex_of_isSigma1 modelsISigma0_empty hφ
  obtain ⟨θP, hθP, hθPiff⟩ := exists_single_all_of_isPi1 modelsISigma0_empty hψ
  let σ : Fin (p + 2) → L2Term (p + m + 1) :=
    Fin.snoc (Fin.snoc (fun i : Fin p ↦ .var (Fin.castAdd m i).castSucc)
      (t.rename (Fin.natAdd p)).lift) (.var (Fin.last (p + m)))
  have hσ : ∀ (v : Fin m → ElemCut) (y : ElemCut),
      (fun i : Fin (p + 2) ↦ (σ i).eval (Fin.snoc (Fin.append w v) y)) =
        Fin.snoc (Fin.snoc w (t.eval v)) y := fun v y ↦ by
    ext i; cases i using Fin.lastCases with
    | last => simp [σ]
    | cast i => cases i using Fin.lastCases with
      | last =>
        simp only [σ, Fin.snoc_castSucc, Fin.snoc_last, L2Term.eval_lift, L2Term.eval_rename]
        exact congrArg Subtype.val (L2Term.eval_congr (M := ElemCut) t fun j ↦ by simp)
      | cast i => simp [σ]
  exact ⟨⟨p, w, θS.substVars σ, hθS.substVars σ, fun v ↦ by
      simp only [L2Formula.holds_substVars, hσ, hφiff, hθSiff]⟩,
    ⟨p, w, θP.substVars σ, hθP.substVars σ, fun v ↦ by
      simp only [L2Formula.holds_substVars, hσ, hψiff, hθPiff]⟩⟩

private theorem elim_delta1_isSigma0 {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0) :
    ∀ (S : Fin k → Set ElemCut), (∀ j, S j ∈ Delta1Def) →
      IsSigma1Def0 (fun v ↦ φ.Holds v S) ∧ IsPi1Def0 (fun v ↦ φ.Holds v S) := by
  induction hφ with
  | falsum => intro _ _; exact ⟨isSigma1Def0_of_sigma0 .falsum, isPi1Def0_of_sigma0 .falsum⟩
  | eq t₁ t₂ =>
    intro _ _; exact ⟨isSigma1Def0_of_sigma0 (.eq t₁ t₂), isPi1Def0_of_sigma0 (.eq t₁ t₂)⟩
  | le t₁ t₂ =>
    intro _ _; exact ⟨isSigma1Def0_of_sigma0 (.le t₁ t₂), isPi1Def0_of_sigma0 (.le t₁ t₂)⟩
  | mem j t => intro S hS; exact isSigma1Def0_and_isPi1Def0_mem t (hS j)
  | @imp _ _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    intro S hS
    have heq : (fun v ↦ (L2Formula.imp φ₁ φ₂).Holds v S) =
        fun v ↦ ¬ φ₁.Holds v S ∨ φ₂.Holds v S := by ext v; simp; tauto
    rw [heq]
    exact ⟨isSigma1Def0_or (isSigma1Def0_not_iff.mpr (ih₁ S hS).2) (ih₂ S hS).1,
      isPi1Def0_or (isPi1Def0_not_iff.mpr (ih₁ S hS).1) (ih₂ S hS).2⟩
  | bdAllLe b _ ih =>
    intro S hS; simp only [L2Formula.holds_bdAllLe]
    exact ⟨isSigma1Def0_bdAllLe b (ih S hS).1, isPi1Def0_bdAllLe b (ih S hS).2⟩
  | bdExLe b _ ih =>
    intro S hS; simp only [L2Formula.holds_bdExLe]
    exact ⟨isSigma1Def0_bdExLe b (ih S hS).1, isPi1Def0_bdExLe b (ih S hS).2⟩

private theorem elim_delta1_isSigma1 {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma 1) :
    ∀ (S : Fin k → Set ElemCut), (∀ j, S j ∈ Delta1Def) →
      IsSigma1Def0 (fun v ↦ φ.Holds v S) := by
  induction hφ with
  | base h0 => intro S hS; exact (elim_delta1_isSigma0 h0 S hS).1
  | ex _ ih => intro S hS; simpa only [L2Formula.holds_ex] using isSigma1Def0_ex (ih S hS)

private theorem elim_delta1_isPi1 {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsPi 1) :
    ∀ (S : Fin k → Set ElemCut), (∀ j, S j ∈ Delta1Def) →
      IsPi1Def0 (fun v ↦ φ.Holds v S) := by
  induction hφ with
  | base h0 => intro S hS; exact (elim_delta1_isSigma0 h0 S hS).2
  | all _ ih => intro S hS; simpa only [L2Formula.holds_all] using isPi1Def0_all (ih S hS)

/-- **Set-parameter elimination for $\Sigma^0_0$ formulas**: every $\Sigma^0_0$ formula with set
parameters in `ElemCut.Delta1Def` is equivalent over `ElemCut` to both a parameter-free $\Sigma^0_1$
formula and a parameter-free $\Pi^0_1$ formula with extra first-order parameters. -/
theorem exists_sigma1_pi1_elim_delta1 {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma0)
    (S : Fin k → Set ElemCut) (hS : ∀ j, S j ∈ Delta1Def) :
    ∃ (p : ℕ) (w : Fin p → ElemCut) (α β : L2Formula (p + m) 0),
      α.IsSigma 1 ∧ β.IsPi 1 ∧
      (∀ v : Fin m → ElemCut, φ.Holds v S ↔ α.Holds (Fin.append w v) Fin.elim0) ∧
      (∀ v : Fin m → ElemCut, φ.Holds v S ↔ β.Holds (Fin.append w v) Fin.elim0) := by
  obtain ⟨⟨p₁, w₁, θ₁, hθ₁, hiff₁⟩, ⟨p₂, w₂, θ₂, hθ₂, hiff₂⟩⟩ := elim_delta1_isSigma0 hφ S hS
  let ρ₁ := liftFinMap (appendLeftMap p₁ p₂ m); let ρ₂ := liftFinMap (appendRightMap p₁ p₂ m)
  refine ⟨p₁ + p₂, Fin.append w₁ w₂, (θ₁.renameVars ρ₁).ex, (θ₂.renameVars ρ₂).all,
    L2Formula.IsSigma.ex_isSigma0 (hθ₁.renameVars ρ₁),
    L2Formula.IsPi.all_isSigma0 (hθ₂.renameVars ρ₂), fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [L2Formula.holds_ex, L2Formula.holds_renameVars, ρ₁, snoc_comp_liftFinMap,
      append_comp_appendLeftMap, hiff₁]
  · simp only [L2Formula.holds_all, L2Formula.holds_renameVars, ρ₂, snoc_comp_liftFinMap,
      append_comp_appendRightMap, hiff₂]

/-- **Set-parameter elimination for $\Sigma^0_1$ formulas** over `(ElemCut, ElemCut.Delta1Def)`. -/
theorem exists_sigma1_elim_delta1 {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsSigma 1)
    (S : Fin k → Set ElemCut) (hS : ∀ j, S j ∈ Delta1Def) :
    ∃ (p : ℕ) (w : Fin p → ElemCut) (α : L2Formula (p + m) 0),
      α.IsSigma 1 ∧ ∀ v : Fin m → ElemCut, φ.Holds v S ↔ α.Holds (Fin.append w v) Fin.elim0 := by
  obtain ⟨p, w, θ, hθ, hiff⟩ := elim_delta1_isSigma1 hφ S hS
  exact ⟨p, w, θ.ex, L2Formula.IsSigma.ex_isSigma0 hθ, fun v ↦ by
    simp only [L2Formula.holds_ex, hiff]⟩

/-- **Set-parameter elimination for $\Pi^0_1$ formulas** over `(ElemCut, ElemCut.Delta1Def)`. -/
theorem exists_pi1_elim_delta1 {m k : ℕ} {φ : L2Formula m k} (hφ : φ.IsPi 1)
    (S : Fin k → Set ElemCut) (hS : ∀ j, S j ∈ Delta1Def) :
    ∃ (p : ℕ) (w : Fin p → ElemCut) (β : L2Formula (p + m) 0),
      β.IsPi 1 ∧ ∀ v : Fin m → ElemCut, φ.Holds v S ↔ β.Holds (Fin.append w v) Fin.elim0 := by
  obtain ⟨p, w, θ, hθ, hiff⟩ := elim_delta1_isPi1 hφ S hS
  exact ⟨p, w, θ.all, L2Formula.IsPi.all_isSigma0 hθ, fun v ↦ by
    simp only [L2Formula.holds_all, hiff]⟩

/-- `(ElemCut, ElemCut.Delta1Def)` satisfies $\Delta^0_1$-comprehension. -/
theorem modelsDelta1CA : ModelsDelta1CA ElemCut Delta1Def := by
  intro m k φ ψ hφ hψ v S hS hequiv
  obtain ⟨p₁, w₁, α, hα, hαiff⟩ := exists_sigma1_elim_delta1 hφ S hS
  obtain ⟨p₂, w₂, β, hβ, hβiff⟩ := exists_pi1_elim_delta1 hψ S hS
  let ρ₁ : Fin (p₁ + (m + 1)) → Fin (((p₁ + p₂) + m) + 1) := liftFinMap (appendLeftMap p₁ p₂ m)
  let ρ₂ : Fin (p₂ + (m + 1)) → Fin (((p₁ + p₂) + m) + 1) := liftFinMap (appendRightMap p₁ p₂ m)
  refine ⟨(p₁ + p₂) + m, α.renameVars ρ₁, β.renameVars ρ₂,
    Fin.append (Fin.append w₁ w₂) v, hα.renameVars ρ₁, hβ.renameVars ρ₂, fun x ↦ ?_, fun x ↦ ?_⟩
  · change φ.Holds (Fin.snoc v x) S ↔ _
    rw [L2Formula.holds_renameVars]; dsimp only [ρ₁]
    rw [snoc_comp_liftFinMap, append_comp_appendLeftMap, hαiff]; simp only [Fin.append_snoc]
  · change φ.Holds (Fin.snoc v x) S ↔ _
    rw [L2Formula.holds_renameVars]; dsimp only [ρ₂]
    rw [snoc_comp_liftFinMap, append_comp_appendRightMap, hequiv, hβiff]
    simp only [Fin.append_snoc]

/-- `(ElemCut, ElemCut.Delta1Def)` satisfies $\mathsf{I}\Sigma^0_0$ with set parameters. -/
theorem modelsISigma0 : ModelsISigma 0 ElemCut Delta1Def := by
  intro m k φ hφ v S hS h0 hstep a
  obtain ⟨⟨p₁, w₁, θ₁, hθ₁, hiff₁⟩, ⟨p₂, w₂, θ₂, hθ₂, hiff₂⟩⟩ := elim_delta1_isSigma0 hφ S hS
  let ρ₁ : Fin (p₁ + (m + 1) + 1) → Fin (((p₁ + p₂) + m) + 2) :=
    liftFinMap (liftFinMap (appendLeftMap p₁ p₂ m))
  let ρ₂ : Fin (p₂ + (m + 1) + 1) → Fin (((p₁ + p₂) + m) + 2) :=
    liftFinMap (liftFinMap (appendRightMap p₁ p₂ m))
  let u : Fin ((p₁ + p₂) + m) → ElemCut := Fin.append (Fin.append w₁ w₂) v
  let α : L2Formula (((p₁ + p₂) + m) + 2) 0 := θ₁.renameVars ρ₁
  let β : L2Formula (((p₁ + p₂) + m) + 2) 0 := θ₂.renameVars ρ₂
  have hα : α.IsSigma0 := hθ₁.renameVars ρ₁; have hβ : β.IsSigma0 := hθ₂.renameVars ρ₂
  have hα_iff : ∀ x : ElemCut,
      φ.Holds (Fin.snoc v x) S ↔ ∃ y : ElemCut, α.Holds (Fin.snoc (Fin.snoc u x) y) Fin.elim0 :=
    fun x ↦ (hiff₁ (Fin.snoc v x)).trans (exists_congr fun y ↦ by
      dsimp only [α, ρ₁, u]
      rw [L2Formula.holds_renameVars, snoc_comp_liftFinMap, snoc_comp_liftFinMap,
        append_comp_appendLeftMap]
      simp only [Fin.append_snoc])
  have hβ_iff : ∀ x : ElemCut,
      φ.Holds (Fin.snoc v x) S ↔ ∀ y : ElemCut, β.Holds (Fin.snoc (Fin.snoc u x) y) Fin.elim0 :=
    fun x ↦ (hiff₂ (Fin.snoc v x)).trans (forall_congr' fun y ↦ by
      dsimp only [β, ρ₂, u]
      rw [L2Formula.holds_renameVars, snoc_comp_liftFinMap, snoc_comp_liftFinMap,
        append_comp_appendRightMap]
      simp only [Fin.append_snoc])
  have htot : ∀ x < a + 1, ∃ y : ElemCut,
      (α.or β.not).Holds (Fin.snoc (Fin.snoc u x) y) Fin.elim0 := fun x _ ↦ by
    simp only [L2Formula.holds_or, L2Formula.holds_not]
    by_cases hx : φ.Holds (Fin.snoc v x) S
    · obtain ⟨y, hy⟩ := (hα_iff x).mp hx; exact ⟨y, Or.inl hy⟩
    · have hnot : ¬ ∀ y, β.Holds (Fin.snoc (Fin.snoc u x) y) Fin.elim0 :=
        fun h ↦ hx ((hβ_iff x).mpr h)
      push Not at hnot; obtain ⟨y, hy⟩ := hnot; exact ⟨y, Or.inr hy⟩
  obtain ⟨B, hB⟩ := modelsBSigma1_empty (α.or β.not) (L2Formula.IsSigma.of_isSigma0 (hα.or hβ.not))
    u Fin.elim0 (fun j ↦ Fin.elim0 j) (a + 1) htot
  have hbdd : ∀ x ≤ a,
      φ.Holds (Fin.snoc v x) S ↔ ∃ y < B, α.Holds (Fin.snoc (Fin.snoc u x) y) Fin.elim0 := by
    intro x hxa; refine ⟨fun hx ↦ ?_, fun ⟨y, _, hy⟩ ↦ (hα_iff x).mpr ⟨y, hy⟩⟩
    obtain ⟨y, hyB, hy⟩ := hB x (ExpArith.lt_add_one_iff.mpr hxa)
    simp only [L2Formula.holds_or, L2Formula.holds_not] at hy
    exact ⟨y, hyB, hy.resolve_right (not_not.mpr ((hβ_iff x).mp hx y))⟩
  let q := (p₁ + p₂) + m
  let τ : Fin (q + 2) → Fin (q + 4) :=
    liftFinMap (liftFinMap (fun i : Fin q ↦ i.castSucc.castSucc))
  let ψ : L2Formula (q + 3) 0 :=
    .imp (.le (.var (Fin.last (q + 2))) (.var (Fin.last q).castSucc.castSucc))
      (L2Formula.bdExLt (.var (Fin.last (q + 1)).castSucc) (α.renameVars τ))
  have hψ : ψ.IsSigma 0 := L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (hα.renameVars τ))
  let u0 : Fin (q + 2) → ElemCut := Fin.snoc (Fin.snoc u a) B
  have hev : ∀ x : ElemCut, ψ.Holds (Fin.snoc u0 x) Fin.elim0 ↔
      (x ≤ a → ∃ y < B, α.Holds (Fin.snoc (Fin.snoc u x) y) Fin.elim0) := fun x ↦ by
    simp only [ψ, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
      L2Formula.holds_renameVars, L2Term.eval_var, u0, Fin.snoc_last, Fin.snoc_castSucc,
      τ, snoc_comp_liftFinMap]
    refine imp_congr_right fun _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    have hvec : (Fin.snoc (Fin.snoc u a) B ∘ fun i : Fin q ↦ i.castSucc.castSucc) = u := by
      ext i; simp
    rw [hvec]
  have hbase : ψ.Holds (Fin.snoc u0 0) Fin.elim0 := (hev 0).mpr fun h0a ↦ (hbdd 0 h0a).mp h0
  have hst : ∀ x : ElemCut,
      ψ.Holds (Fin.snoc u0 x) Fin.elim0 → ψ.Holds (Fin.snoc u0 (x + 1)) Fin.elim0 :=
    fun x hx ↦ (hev (x + 1)).mpr fun hx1 ↦
      have hxa : x ≤ a := le_trans (le_of_lt (ExpArith.lt_add_one x)) hx1
      (hbdd (x + 1) hx1).mp (hstep x ((hbdd x hxa).mpr ((hev x).mp hx hxa)))
  exact (hbdd a le_rfl).mpr
    ((hev a).mp (modelsISigma0_empty ψ hψ u0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hst a) le_rfl)

/-- `(ElemCut, ElemCut.Delta1Def)` satisfies $\mathsf{B}\Sigma^0_1$ with set parameters. -/
theorem modelsBSigma1 : ModelsBSigma 1 ElemCut Delta1Def := by
  intro m k φ hφ v S hS a hall
  obtain ⟨p, w, α, hα, hαiff⟩ := exists_sigma1_elim_delta1 hφ S hS
  have hhall : ∀ x < a, ∃ y : ElemCut,
      α.Holds (Fin.snoc (Fin.snoc (Fin.append w v) x) y) Fin.elim0 := fun x hx ↦
    let ⟨y, hy⟩ := hall x hx
    ⟨y, by rw [← Fin.append_snoc, ← Fin.append_snoc]; exact (hαiff _).mp hy⟩
  obtain ⟨b, hb⟩ := modelsBSigma1_empty α hα (Fin.append w v) Fin.elim0 (fun j ↦ Fin.elim0 j) a
    hhall
  refine ⟨b, fun x hx ↦ ?_⟩
  obtain ⟨y, hyb, hy⟩ := hb x hx
  rw [← Fin.append_snoc, ← Fin.append_snoc] at hy
  exact ⟨y, hyb, (hαiff _).mpr hy⟩

/-- **Genuine nonstandard model of $\mathsf{RCA}_0^*$**: `(ElemCut, ElemCut.Delta1Def)` satisfies
$\mathsf{RCA}_0^* = \mathsf{I}\Sigma^0_0 + \Delta^0_1\text{-}\mathsf{CA}$. -/
theorem modelsRCA0Star : ModelsRCA0Star ElemCut Delta1Def := ⟨modelsISigma0, modelsDelta1CA⟩

end ElemCut
end RCA0StarModel

section NonElementaryIndependence

/-- Every finite sequence function `i ↦ if i < N then seqAt B c i else 0` is coded in every model
of $\mathsf{RCA}_0^*$. -/
theorem ModelsRCA0Star.isCodedFun_ite_lt_seqAt {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0Star M 𝒮) (B c N : M) :
    IsCodedFun M 𝒮 (fun i ↦ if i < N then ExpArith.seqAt B c i else 0) := by
  let φ : L2Formula 5 0 :=
    (L2Formula.and (L2Formula.lt (.var (Fin.last 3).castSucc)
        (.var (Fin.last 2).castSucc.castSucc))
      (ExpArith.seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last 1).castSucc.castSucc.castSucc)
        (.var (Fin.last 3).castSucc) (.var (Fin.last 4)))).or
    (L2Formula.and (L2Formula.le (.var (Fin.last 2).castSucc.castSucc)
        (.var (Fin.last 3).castSucc))
      (.eq (.var (Fin.last 4)) .zero))
  have hφ : φ.IsSigma0 :=
    (L2Formula.IsSigma0.and (.lt _ _) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)).or
      (L2Formula.IsSigma0.and (.le _ _) (.eq _ _))
  let v : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 B) c) N
  refine hRCA.isCodedFun_of_delta1 φ φ (L2Formula.IsSigma.of_isSigma0 hφ)
    (L2Formula.IsPi.of_isSigma0 hφ) v Fin.elim0 (fun j ↦ Fin.elim0 j) _
    (fun x y ↦ ?_) (fun _ _ ↦ Iff.rfl)
  simp only [φ, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_le,
    L2Formula.holds_eq, ExpArith.holds_seqAtEqFormula_iff hRCA.1, L2Term.eval_var, L2Term.eval_zero,
    v, Fin.snoc_last, Fin.snoc_castSucc]
  split_ifs with hlt
  · exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd hlt (not_lt_of_ge h2.1)),
      fun h ↦ Or.inl ⟨hlt, h⟩⟩
  · exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hlt) (fun h2 ↦ h2.2.symm),
      fun h ↦ Or.inr ⟨not_lt.mp hlt, h.symm⟩⟩

private def natSeqCode (k N : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, 2 ^ (k * i) * g i

private theorem natSeqCode_spec (k N : ℕ) (g : ℕ → ℕ) (hg : ∀ i < N, g i < 2 ^ k) :
    natSeqCode k N g < 2 ^ (k * N) ∧ ∀ i < N, ExpArith.seqAt k (natSeqCode k N g) i = g i := by
  induction N with
  | zero =>
    simp only [natSeqCode, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero]
    exact ⟨Nat.zero_lt_one, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨hcode, hprev⟩ := ih (fun i hi ↦ hg i (Nat.lt_succ_of_lt hi))
    have happ := ExpArith.seqAt_append (modelsISigma_nat 0 ∅) hcode (hg N (Nat.lt_succ_self N))
    change natSeqCode k N g + 2 ^ (k * N) * g N < 2 ^ (k * (N + 1)) ∧
      ExpArith.seqAt k (natSeqCode k N g + 2 ^ (k * N) * g N) N = g N ∧
      ∀ i < N, ExpArith.seqAt k (natSeqCode k N g + 2 ^ (k * N) * g N) i =
        ExpArith.seqAt k (natSeqCode k N g) i at happ
    rw [show natSeqCode k (N + 1) g = natSeqCode k N g + 2 ^ (k * N) * g N by
      simp [natSeqCode, Finset.sum_range_succ]]
    refine ⟨happ.1, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [happ.2.2 i hlt, hprev i hlt]
    · exact happ.2.1

namespace ElemCut

/-- Any sequence $g : \mathbb{N} \to \mathbb{N}$ that eventually outgrows every fixed-height
iterated base-$2$ tower `Nat.iterExpTwo k` strictly dominates every element of `ElemCut`. -/
theorem not_mem_of_eventually_iterExpTwo_lt {g : ℕ → ℕ}
    (hg : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, Nat.iterExpTwo k n < g n)
    (x : ElemCut) : x.val < HyperNat.ofSeq g := by
  obtain ⟨k, hk⟩ := x.property
  refine lt_of_le_of_lt hk ?_
  rw [HyperNat.omega_def, HyperNat.iterExp2_ofSeq, HyperNat.ofSeq_lt_iff]
  exact Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (hg k)

/-- **Hyperfunction sequence coding inside `ElemCut` (exponential bound)**: any sequence of
functions $f_n : [0, N_n) \to [0, 2^{B_n})$ is coded by a single $c < 2^{B \cdot N}$ in `ElemCut`,
and its truncation to $[0, N)$ is a coded function in `ElemCut.Delta1Def`. -/
theorem exists_seqCode_of_hyperFun_lt_exp2 {N B : ElemCut} {fN fB : ℕ → ℕ}
    (hN : N.val = HyperNat.ofSeq fN) (hB : B.val = HyperNat.ofSeq fB) (f : ℕ → ℕ → ℕ)
    (hf : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ i < fN n, f n i < 2 ^ fB n) :
    ∃ c : ElemCut, c < ExpArith.exp2 (B * N) ∧
      (∀ (i : ElemCut) (fi : ℕ → ℕ), i < N → i.val = HyperNat.ofSeq fi →
        (ExpArith.seqAt B c i).val = HyperNat.ofSeq (fun n ↦ f n (fi n))) ∧
      IsCodedFun ElemCut Delta1Def (fun i ↦ if i < N then ExpArith.seqAt B c i else 0) := by
  let codeSeq : ℕ → ℕ := fun n ↦ natSeqCode (fB n) (fN n) (f n)
  have hcode_lt : HyperNat.ofSeq codeSeq < (ExpArith.exp2 (B * N)).val := by
    rw [val_exp2, val_mul, hB, hN, HyperNat.ofSeq_mul, HyperNat.exp2_ofSeq, HyperNat.ofSeq_lt_iff]
    exact hf.mono fun n hn ↦ (natSeqCode_spec (fB n) (fN n) (f n) hn).1
  let c : ElemCut := ⟨HyperNat.ofSeq codeSeq, mem_of_le hcode_lt.le⟩
  refine ⟨c, hcode_lt, fun i fi hiN hfi ↦ ?_, modelsRCA0Star.isCodedFun_ite_lt_seqAt B c N⟩
  have hfi_lt : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), fi n < fN n :=
    HyperNat.ofSeq_lt_iff.mp (hfi.symm ▸ hN.symm ▸ hiN)
  have hval_lt : HyperNat.ofSeq (fun n ↦ f n (fi n)) < (ExpArith.exp2 B).val := by
    rw [val_exp2, hB, HyperNat.exp2_ofSeq, HyperNat.ofSeq_lt_iff]
    filter_upwards [hf, hfi_lt] with n hn hlt; exact hn (fi n) hlt
  let val' : ElemCut := ⟨HyperNat.ofSeq (fun n ↦ f n (fi n)), mem_of_le hval_lt.le⟩
  let seqF : L2Formula 4 0 := ExpArith.seqAtEqFormula (.var 0) (.var 1) (.var 2) (.var 3)
  have hseqF : seqF.IsSigma0 := ExpArith.isSigma0_seqAtEqFormula _ _ _ _
  have hnat_ev : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
      seqF.Holds (fun j : Fin 4 ↦ ![fB, codeSeq, fi, fun n ↦ f n (fi n)] j n) Fin.elim0 := by
    filter_upwards [hf, hfi_lt] with n hn hlt
    rw [ExpArith.holds_seqAtEqFormula_iff (modelsISigma_nat 0 ∅)]
    exact (natSeqCode_spec (fB n) (fN n) (f n) hn).2 (fi n) hlt
  have hhyper : seqF.Holds (fun j : Fin 4 ↦ (![B, c, i, val'] j).val) Fin.elim0 := by
    have h := (HyperNat.holds_ofSeq_empty_iff seqF ![fB, codeSeq, fi, fun n ↦ f n (fi n)]).mpr
      hnat_ev
    have hvec : (fun j : Fin 4 ↦ HyperNat.ofSeq (![fB, codeSeq, fi, fun n ↦ f n (fi n)] j)) =
        fun j : Fin 4 ↦ (![B, c, i, val'] j).val := by
      ext j; fin_cases j <;> simp [hB, hfi, c, val']
    rwa [hvec] at h
  have hcut : seqF.Holds ![B, c, i, val'] Fin.elim0 := (holds_isSigma0_iff hseqF _).mpr hhyper
  exact congrArg Subtype.val
    ((ExpArith.holds_seqAtEqFormula_iff modelsISigma0_empty _ _ _ _ _ _).mp hcut)

/-- **Hyperfunction sequence coding inside `ElemCut`**: any sequence of functions
$f_n : [0, N_n) \to [0, B_n)$ is coded by a single $c < 2^{B \cdot N}$ in `ElemCut`, and its
truncation to $[0, N)$ is a coded function in `ElemCut.Delta1Def`. -/
theorem exists_seqCode_of_hyperFun {N B : ElemCut} {fN fB : ℕ → ℕ}
    (hN : N.val = HyperNat.ofSeq fN) (hB : B.val = HyperNat.ofSeq fB) (f : ℕ → ℕ → ℕ)
    (hf : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ i < fN n, f n i < fB n) :
    ∃ c : ElemCut, c < ExpArith.exp2 (B * N) ∧
      (∀ (i : ElemCut) (fi : ℕ → ℕ), i < N → i.val = HyperNat.ofSeq fi →
        (ExpArith.seqAt B c i).val = HyperNat.ofSeq (fun n ↦ f n (fi n))) ∧
      IsCodedFun ElemCut Delta1Def (fun i ↦ if i < N then ExpArith.seqAt B c i else 0) :=
  exists_seqCode_of_hyperFun_lt_exp2 hN hB f
    (hf.mono fun _ hn i hi ↦ lt_trans (hn i hi) Nat.lt_two_pow_self)

/-- **Super-elementary $\Pi^0_2$-unprovability criterion**: if a $\Sigma^0_0$ relation
$\theta(r, n)$ admits no witness $n \le 2_k(r)$ for all sufficiently large $r \in \mathbb{N}$
(at every fixed height $k \in \mathbb{N}$), then $\exists n,\;\theta(\omega, n)$ fails in
`ElemCut`. -/
theorem holds_pi2_false_of_super_elementary (θ : L2Formula 2 0) (hθ : θ.IsSigma0)
    (hsuper : ∀ k : ℕ, ∀ᶠ r in Filter.atTop,
      ∀ n ≤ Nat.iterExpTwo k r, ¬ θ.Holds ![r, n] Fin.elim0) :
    ¬ ∃ n : ElemCut, θ.Holds ![ElemCut.omega, n] Fin.elim0 := by
  rintro ⟨n, hn⟩
  obtain ⟨fn, hfn⟩ := HyperNat.ofSeq_surjective n.val; obtain ⟨k, hk⟩ := n.property
  have hfn_le : ∀ᶠ r in (Filter.hyperfilter ℕ : Filter ℕ), fn r ≤ Nat.iterExpTwo k r := by
    rw [← hfn, HyperNat.omega_def, HyperNat.iterExp2_ofSeq, HyperNat.ofSeq_le_iff] at hk; exact hk
  have hθ_hyper : θ.Holds (fun i : Fin 2 ↦ HyperNat.ofSeq (![id, fn] i)) Fin.elim0 := by
    have h := (holds_isSigma0_iff hθ ![ElemCut.omega, n]).mp hn
    have hvec : (fun i : Fin 2 ↦ (![ElemCut.omega, n] i).val) =
        fun i : Fin 2 ↦ HyperNat.ofSeq (![id, fn] i) := by
      ext i; fin_cases i <;> simp [HyperNat.omega_def, hfn]
    rwa [hvec] at h
  have hθ_ev : ∀ᶠ r in (Filter.hyperfilter ℕ : Filter ℕ), θ.Holds ![r, fn r] Fin.elim0 :=
    ((HyperNat.holds_ofSeq_empty_iff θ ![id, fn]).mp hθ_hyper).mono fun r hr ↦ by
      have hvec : (fun i : Fin 2 ↦ ![id, fn] i r) = ![r, fn r] := by ext i; fin_cases i <;> rfl
      rwa [hvec] at hr
  have hsup_ev : ∀ᶠ r in (Filter.hyperfilter ℕ : Filter ℕ),
      ∀ m ≤ Nat.iterExpTwo k r, ¬ θ.Holds ![r, m] Fin.elim0 :=
    Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (hsuper k)
  obtain ⟨r, hle, hholds, hno⟩ := (hfn_le.and (hθ_ev.and hsup_ev)).exists
  exact hno (fn r) hle hholds

private theorem two_mul_le_expTowerTwo_nat (s : ℕ) : 2 * s ≤ Nat.expTowerTwo s := by
  induction s with
  | zero => simp [Nat.expTowerTwo_zero]
  | succ s ih =>
    rcases s with _ | s
    · simp [Nat.expTowerTwo_succ, Nat.expTowerTwo_zero]
    · have h2 : 2 ≤ 2 * (s + 1) := by omega
      calc 2 * (s + 1 + 1) = 2 * (s + 1) + 2 := by ring
        _ ≤ 2 * (s + 1) + 2 * (s + 1) := Nat.add_le_add_left h2 _
        _ ≤ Nat.expTowerTwo (s + 1) + Nat.expTowerTwo (s + 1) := Nat.add_le_add ih ih
        _ ≤ 2 ^ Nat.expTowerTwo (s + 1) := nat_add_self_le_two_pow _
        _ = Nat.expTowerTwo (s + 1 + 1) := (Nat.expTowerTwo_succ (s + 1)).symm

private theorem iterExpTwo_lt_expTowerTwo_nat (j r : ℕ) (hr : 2 * j + 2 ≤ r) :
    Nat.iterExpTwo j r < Nat.expTowerTwo r := by
  set s := r - j - 1
  have hrs : r ≤ 2 * s := by omega
  have hjs : j + (s + 1) = r := by omega
  calc Nat.iterExpTwo j r
      ≤ Nat.iterExpTwo j (Nat.expTowerTwo s) :=
        Nat.monotone_iterExpTwo j (le_trans hrs (two_mul_le_expTowerTwo_nat s))
    _ = Nat.iterExpTwo j (Nat.iterExpTwo (s + 1) 0) := by rw [Nat.expTowerTwo_eq_iterExpTwo]
    _ = Nat.iterExpTwo (j + (s + 1)) 0 := (Nat.iterExpTwo_add j (s + 1) 0).symm
    _ = Nat.iterExpTwo r 0 := by rw [hjs]
    _ < Nat.iterExpTwo (r + 1) 0 := Nat.lt_iterExpTwo_succ_self r 0
    _ = Nat.expTowerTwo r := (Nat.expTowerTwo_eq_iterExpTwo r).symm

/-- `ElemCut` refutes $\mathsf{I}\Sigma^0_1$ (witnessed by the totality of the super-elementary
iterated base-$2$ tower $k \mapsto \mathrm{expTowerTwo}(k)$). -/
theorem not_modelsISigma_one : ¬ ModelsISigma 1 ElemCut Delta1Def := by
  intro hI1
  let θ : L2Formula 2 0 :=
    L2Formula.bdExLt (.exp2 (.mul (.var 1) (.add (.var 0) .one)))
      (.and (ExpArith.seqAtEqFormula (.var 1) (.var 2) .zero .one)
        (.and (ExpArith.seqAtEqFormula (.var 1) (.var 2) (.var 0) (.var 1))
          (L2Formula.bdAllLt (.var 0)
            (L2Formula.bdExLt (.exp2 (.var 1))
              (.and (ExpArith.seqAtEqFormula (.var 1) (.var 2) (.var 3) (.var 4))
                (ExpArith.seqAtEqFormula (.var 1) (.var 2) (.add (.var 3) .one)
                  (.exp2 (.var 4))))))))
  have hθ : θ.IsSigma0 :=
    .bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
      (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
        (.bdAllLt _ (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
          (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))))))
  have hθ_eval : ∀ {M : Type} [ExpArith M] {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮)
      (k y : M), θ.Holds ![k, y] Fin.elim0 ↔
        ∃ c < ExpArith.exp2 (y * (k + 1)),
          ExpArith.seqAt y c 0 = 1 ∧ ExpArith.seqAt y c k = y ∧
          ∀ i < k, ExpArith.seqAt y c (i + 1) = ExpArith.exp2 (ExpArith.seqAt y c i) := by
    intro M _ 𝒮 hI0 k y
    simp only [θ, L2Formula.holds_bdExLt, L2Formula.holds_and, L2Formula.holds_bdAllLt,
      ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
      L2Term.eval_add, L2Term.eval_one, L2Term.eval_zero]
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    have ha : ∀ u : M, (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
        (Fin.snoc (α := fun _ ↦ M) ![k, y] c) i) u) 1 = y := fun _ ↦ by simp
    have hb : ∀ u : M, (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
        (Fin.snoc (α := fun _ ↦ M) ![k, y] c) i) u) 2 = c := fun _ ↦ by simp
    have hc : ∀ u : M, (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
        (Fin.snoc (α := fun _ ↦ M) ![k, y] c) i) u) 3 = i := fun _ ↦ by simp
    have hd : ∀ u : M, (Fin.snoc (α := fun _ ↦ M) (Fin.snoc (α := fun _ ↦ M)
        (Fin.snoc (α := fun _ ↦ M) ![k, y] c) i) u) 4 = u := fun _ ↦ by simp
    simp only [ha, hb, hc, hd]
    exact ⟨fun ⟨_, _, hu, hnext⟩ ↦ hu ▸ hnext,
      fun hnext ↦ ⟨ExpArith.seqAt y c i, ExpArith.seqAt_lt hI0 y c i, rfl, hnext⟩⟩
  have h12 : (1 : ElemCut) < 2 := by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
  have hseq11 : ExpArith.seqAt (1 : ElemCut) 1 0 = 1 := by
    rw [ExpArith.seqAt_def, mul_zero, ExpArith.exp2_zero, ExpArith.exp2_one,
      (ExpArith.divM_eq_and_modM_eq (q := 1) (r := 0) (by simp) zero_lt_one).1]
    exact (ExpArith.divM_eq_and_modM_eq (q := 0) (r := 1) (by simp) h12).2
  have hbase : θ.ex.Holds (Fin.snoc Fin.elim0 (0 : ElemCut)) Fin.elim0 := by
    rw [L2Formula.holds_ex]; refine ⟨1, ?_⟩
    have hvec : Fin.snoc (Fin.snoc Fin.elim0 (0 : ElemCut)) 1 = ![0, 1] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, hθ_eval modelsISigma0_empty]
    exact ⟨1, by rw [zero_add, mul_one, ExpArith.exp2_one]; exact h12, hseq11, hseq11,
      fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep : ∀ k : ElemCut,
      θ.ex.Holds (Fin.snoc Fin.elim0 k) Fin.elim0 →
      θ.ex.Holds (Fin.snoc Fin.elim0 (k + 1)) Fin.elim0 := by
    intro k hk; rw [L2Formula.holds_ex] at hk ⊢; obtain ⟨y, hy⟩ := hk
    have hvec1 : Fin.snoc (Fin.snoc Fin.elim0 k) y = ![k, y] := by ext i; fin_cases i <;> rfl
    rw [hvec1, hθ_eval modelsISigma0_empty] at hy; obtain ⟨c, _, hc0, hck, hcstep⟩ := hy
    let y' : ElemCut := ExpArith.exp2 y
    let γ : L2Formula 5 0 :=
      (L2Formula.and (.le (.var 3) (.var 0))
        (ExpArith.seqAtEqFormula (.var 1) (.var 2) (.var 3) (.var 4))).or
      (L2Formula.and (.eq (.var 3) (.add (.var 0) .one)) (.eq (.var 4) (.exp2 (.var 1))))
    have hγ : γ.IsSigma0 :=
      (L2Formula.IsSigma0.and (.le _ _) (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)).or
        (L2Formula.IsSigma0.and (.eq _ _) (.eq _ _))
    let v0 : Fin 3 → ElemCut := ![k, y, c]
    have hγ_ev : ∀ i val : ElemCut, γ.Holds (Fin.snoc (Fin.snoc v0 i) val) Fin.elim0 ↔
        (i ≤ k ∧ ExpArith.seqAt y c i = val) ∨ (i = k + 1 ∧ val = y') := fun i val ↦ by
      let w : Fin 5 → ElemCut := Fin.snoc (Fin.snoc v0 i) val
      have h0 : w 0 = k := by simp [w, v0]
      have h1 : w 1 = y := by simp [w, v0]
      have h2 : w 2 = c := by simp [w, v0]
      have h3 : w 3 = i := by simp [w, v0]
      have h4 : w 4 = val := by simp [w, v0]
      change γ.Holds w Fin.elim0 ↔ _
      simp only [γ, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_le, L2Formula.holds_eq,
        ExpArith.holds_seqAtEqFormula_iff modelsISigma0_empty, L2Term.eval_var, L2Term.eval_add,
        L2Term.eval_one, L2Term.eval_exp2, y', h0, h1, h2, h3, h4]
    obtain ⟨c', hc', hsat⟩ := ExpArith.exists_seq_code_of_isigma0 modelsISigma0_empty γ hγ v0
      Fin.elim0 (fun j ↦ Fin.elim0 j) y' (k + 1 + 1) fun i hi ↦ by
        rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hlt | heq
        · exact ⟨ExpArith.seqAt y c i, lt_trans (ExpArith.seqAt_lt modelsISigma0_empty y c i)
            (ExpArith.lt_exp2 y'), (hγ_ev i _).mpr (Or.inl ⟨ExpArith.lt_add_one_iff.mp hlt, rfl⟩)⟩
        · exact ⟨y', ExpArith.lt_exp2 y', (hγ_ev i y').mpr (Or.inr ⟨heq, rfl⟩)⟩
    have hval_le : ∀ i ≤ k, ExpArith.seqAt y' c' i = ExpArith.seqAt y c i := fun i hi ↦ by
      have hi' : i < k + 1 + 1 :=
        lt_trans (ExpArith.lt_add_one_iff.mpr hi) (ExpArith.lt_add_one (k + 1))
      rcases (hγ_ev i _).mp (hsat i hi') with ⟨_, h⟩ | ⟨heq, _⟩
      · exact h.symm
      · exact absurd (heq ▸ hi) (not_le_of_gt (ExpArith.lt_add_one k))
    have hval_last : ExpArith.seqAt y' c' (k + 1) = y' := by
      rcases (hγ_ev (k + 1) _).mp (hsat (k + 1) (ExpArith.lt_add_one (k + 1))) with
        ⟨hle, _⟩ | ⟨_, h⟩
      · exact absurd hle (not_le_of_gt (ExpArith.lt_add_one k))
      · exact h
    refine ⟨y', ?_⟩
    have hvec2 : Fin.snoc (Fin.snoc Fin.elim0 (k + 1)) y' = ![k + 1, y'] := by
      ext i; fin_cases i <;> rfl
    rw [hvec2, hθ_eval modelsISigma0_empty]
    refine ⟨c', hc', by rw [hval_le 0 zero_le, hc0], hval_last, fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hilt | rfl
    · rw [hval_le (i + 1) (ExpArith.add_one_le_iff.mpr hilt), hval_le i (le_of_lt hilt),
        hcstep i hilt]
    · rw [hval_last, hval_le i le_rfl, hck]
  have homega := hI1 θ.ex (L2Formula.IsSigma.ex_isSigma0 hθ) Fin.elim0 Fin.elim0
    (fun j ↦ Fin.elim0 j) hbase hstep ElemCut.omega
  rw [L2Formula.holds_ex] at homega
  have homega' : ∃ n : ElemCut, θ.Holds ![ElemCut.omega, n] Fin.elim0 := by
    obtain ⟨n, hn⟩ := homega
    have hvec : Fin.snoc (Fin.snoc Fin.elim0 ElemCut.omega) n = ![ElemCut.omega, n] := by
      ext i; fin_cases i <;> rfl
    exact ⟨n, hvec ▸ hn⟩
  refine holds_pi2_false_of_super_elementary θ hθ (fun j ↦ ?_) homega'
  rw [Filter.eventually_atTop]
  refine ⟨2 * j + 2, fun r hr n hn hhold ↦ ?_⟩
  obtain ⟨c, _, hc0, hcr, hcstep⟩ := (hθ_eval (modelsISigma_nat 0 ∅) r n).mp hhold
  have htrace : ∀ i ≤ r, ExpArith.seqAt n c i = Nat.expTowerTwo i := fun i hi ↦ by
    induction i with
    | zero => exact hc0.trans Nat.expTowerTwo_zero.symm
    | succ i ih => rw [hcstep i (by omega), ih (by omega)]; exact (Nat.expTowerTwo_succ i).symm
  exact not_lt_of_ge ((hcr.symm.trans (htrace r le_rfl)) ▸ hn)
    (iterExpTwo_lt_expTowerTwo_nat j r hr)

/-- `(ElemCut, ElemCut.Delta1Def)` is not a model of $\mathsf{RCA}_0$. -/
theorem not_modelsRCA0 : ¬ ModelsRCA0 ElemCut Delta1Def := fun h ↦ not_modelsISigma_one h.2

end ElemCut

/-- Separation witness: there exists a genuine second-order structure $(M, \mathcal{S})$ satisfying
$\mathsf{RCA}_0^*$ that fails $\mathsf{RCA}_0$. -/
theorem exists_modelsRCA0Star_not_modelsRCA0 :
    ∃ (M : Type) (_ : ExpArith M) (𝒮 : Set (Set M)),
      ModelsRCA0Star M 𝒮 ∧ ¬ ModelsRCA0 M 𝒮 :=
  ⟨ElemCut, inferInstance, ElemCut.Delta1Def, ElemCut.modelsRCA0Star, ElemCut.not_modelsRCA0⟩

/-- Strong separation witness: there exists a genuine second-order structure $(M, \mathcal{S})$
satisfying $\mathsf{RCA}_0^* + \mathsf{B}\Sigma^0_1$ that fails $\mathsf{RCA}_0$. -/
theorem exists_modelsRCA0Star_modelsBSigma1_not_modelsRCA0 :
    ∃ (M : Type) (_ : ExpArith M) (𝒮 : Set (Set M)),
      ModelsRCA0Star M 𝒮 ∧ ModelsBSigma 1 M 𝒮 ∧ ¬ ModelsRCA0 M 𝒮 :=
  ⟨ElemCut, inferInstance, ElemCut.Delta1Def,
    ElemCut.modelsRCA0Star, ElemCut.modelsBSigma1, ElemCut.not_modelsRCA0⟩

end NonElementaryIndependence
