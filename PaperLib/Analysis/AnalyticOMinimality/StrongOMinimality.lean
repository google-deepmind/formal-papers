/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.ModelTheory.OMinimality.Basic

import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry
import PaperLib.ModelTheory.OMinimality.Closure.Selector
import PaperLib.ModelTheory.OMinimality.Monotonicity.Defs
import PaperLib.ModelTheory.OMinimality.Monotonicity.Global
import PaperLib.ModelTheory.OMinimality.Monotonicity.Local
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform Finiteness and Strong O-Minimality for Real O-Minimal Expansions

Proves uniform finiteness for every geometric o-minimal structure `D : Real.OMinimalStructure` on
`ℝ` and deduces strong o-minimality for every first-order o-minimal real expansion
`FirstOrder.Language.realExpansion F`.

## Main declarations

* `Real.OMinimalStructure.exists_encard_le_of_forall_finite`: uniform finiteness of finite fibers
  for definable families in any `Real.OMinimalStructure`.
* `Real.isStronglyOMinimal_realExpansion_of_isOMinimal`: every first-order o-minimal real
  expansion `realExpansion F` on `ℝ` is strongly o-minimal.
-/

public section

namespace Real.OMinimalStructure

open FirstOrder FirstOrder.Language MvPolynomial Set

/-! ### 1. Definable-Set Combinators and Unary Skolem / Continuity Bridges -/

private lemma IsDefinable.imp {D : OMinimalStructure} {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : D.IsDefinable A) (hB : D.IsDefinable B) :
    D.IsDefinable {x : Fin n → ℝ | x ∈ A → x ∈ B} :=
  (hA.compl.union hB).of_eq (by ext x; simp [imp_iff_not_or])

private lemma IsDefinable.poly_lt (D : OMinimalStructure) {n : ℕ}
    (P Q : MvPolynomial (Fin n) ℝ) :
    D.IsDefinable {x : Fin n → ℝ | eval x P < eval x Q} :=
  (IsDefinable.poly_le D Q P).compl.of_eq (by ext x; simp)

private lemma IsDefinable.sub_lt (D : OMinimalStructure) (m : ℕ) (i j k : Fin m) :
    D.IsDefinable {u : Fin m → ℝ | u i - u j < u k} :=
  (IsDefinable.poly_lt D (X i - X j) (X k)).of_eq (by ext u; simp)

private lemma IsDefinable.lt_add (D : OMinimalStructure) (m : ℕ) (i j k : Fin m) :
    D.IsDefinable {u : Fin m → ℝ | u i < u j + u k} :=
  (IsDefinable.poly_lt D (X i) (X j + X k)).of_eq (by ext u; simp)

private lemma IsDefinable.coord_eq_const (D : OMinimalStructure) {n : ℕ} (i : Fin n) (c : ℝ) :
    D.IsDefinable {z : Fin n → ℝ | z i = c} :=
  (IsDefinable.poly_zero D (X i - C c)).of_eq (by ext z; simp [sub_eq_zero])

private lemma IsDefinable.preimage_snoc_const {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin (n + 1) → ℝ)} (hA : D.IsDefinable A) (c : ℝ) :
    D.IsDefinable {x : Fin n → ℝ | Fin.snoc x c ∈ A} := by
  refine (hA.inter (IsDefinable.coord_eq_const D (Fin.last n) c)).exists_snoc.of_eq
    (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, Fin.snoc_last]
  exact ⟨fun ⟨t, ht, htc⟩ ↦ htc ▸ ht, fun hx ↦ ⟨c, hx, rfl⟩⟩

private lemma IsDefinable.fix_prefix {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin (n + 2) → ℝ)} (hA : D.IsDefinable A) (a : Fin n → ℝ) :
    D.IsDefinable {u : Fin 2 → ℝ | Fin.snoc (Fin.snoc a (u 0)) (u 1) ∈ A} := by
  let idx : Fin (n + 2) → Fin (2 + n) :=
    Fin.lastCases (Fin.castAdd n 1) (Fin.lastCases (Fin.castAdd n 0) (Fin.natAdd 2))
  have hS : D.IsDefinable {z : Fin (2 + n) → ℝ | z ∘ idx ∈ A} := hA.preimage_coord idx
  have hAll : D.IsDefinable {z : Fin (2 + n) → ℝ | ∀ i, z (Fin.natAdd 2 i) = a i} := by
    have hrec : ∀ k (g : Fin k → Set (Fin (2 + n) → ℝ)), (∀ i, D.IsDefinable (g i)) →
        D.IsDefinable (⋂ i, g i) := fun k ↦ by
      induction k with
      | zero => intro _ _; exact (IsDefinable.univ D _).of_eq (by ext; simp)
      | succ k ih =>
        intro g hg
        exact ((hg 0).inter (ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ))).of_eq (by
          ext z; simpa only [mem_inter_iff, mem_iInter] using
            (@Fin.forall_fin_succ k (z ∈ g ·)).symm)
    exact (hrec n _ fun i ↦ IsDefinable.coord_eq_const D (Fin.natAdd 2 i) (a i)).of_eq
      (by ext z; simp)
  refine (hS.inter hAll).exists_append.of_eq (Set.ext fun u ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff]
  have heval : Fin.append u a ∘ idx = Fin.snoc (Fin.snoc a (u 0)) (u 1) := by
    ext i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i <;>
      simp [idx, Fin.append_left, Fin.append_right]
  refine ⟨fun ⟨y, hyS, hya⟩ ↦ ?_, fun hu ↦ ⟨a, ?_, Fin.append_right u a⟩⟩
  · have hy_eq : y = a := funext fun i ↦ by simpa [Fin.append_right] using hya i
    rwa [hy_eq, heval] at hyS
  · rwa [heval]

private lemma definableFun_add_lang (D : OMinimalStructure) :
    (∅ : Set ℝ).DefinableFun D.lang (fun v : Fin 2 → ℝ ↦ v 0 + v 1) := by
  have hadd : D.IsDefinable {x : Fin 3 → ℝ | x 0 + x 1 = x 2} :=
    (IsDefinable.poly_zero D (X 0 + X 1 - X 2)).of_eq (by ext x; simp [sub_eq_zero])
  rw [Set.empty_definableFun_iff]
  let ts : Fin 3 → D.lang.Term (Option (Fin 2)) :=
    ![Term.var (some 0), Term.var (some 1), Term.var none]
  refine ⟨Relations.formula (R := (⟨_, hadd⟩ : D.lang.Relations 3)) ts, ?_⟩
  ext v
  simp only [Function.tupleGraph, mem_ofPred_eq, Formula.Realize, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]
  change v (some 0) + v (some 1) = v none ↔
    (fun i : Fin 3 ↦ (ts i).realize v) ∈ {x : Fin 3 → ℝ | x 0 + x 1 = x 2}
  simp [ts]

private lemma exists_unary_skolem_definable (D : OMinimalStructure)
    {R : Set (Fin 2 → ℝ)} (hR : D.IsDefinable R) :
    ∃ g : ℝ → ℝ, D.IsDefinable {u : Fin 2 → ℝ | u 1 = g (u 0)} ∧
      ∀ x : ℝ, (∃ y : ℝ, ![x, y] ∈ R) → ![x, g x] ∈ R := by
  let R' : Set (Fin 1 ⊕ Fin 1 → ℝ) := {p | ![p (Sum.inl 0), p (Sum.inr 0)] ∈ R}
  have hR' : (Set.univ : Set ℝ).Definable D.lang R' := by
    have hRlang : (Set.univ : Set ℝ).Definable D.lang R := definable_lang_iff.mpr hR
    convert hRlang.preimage_comp ![Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1)] using 1
    ext p; simp only [R', mem_ofPred_eq, mem_preimage]
    exact iff_of_eq (congrArg (· ∈ R) (by ext i; fin_cases i <;> rfl))
  have he : ∃ e ∈ D.lang.dcl ℝ (univ : Set ℝ), 0 < e :=
    ⟨1, ClosureOperator.le_closure (D.lang.dcl ℝ) univ (mem_univ 1), zero_lt_one⟩
  obtain ⟨s, hs_def, hs_mem⟩ := exists_definableFun_skolem (definableFun_add_lang D)
    (fun z ↦ ⟨z / 2, add_halves z⟩) he hR'
  refine ⟨fun x ↦ s ![x], ?_, fun x ⟨y, hy⟩ ↦ ?_⟩
  · rw [← definable_lang_iff]
    let f : Option (Fin 1) → Fin 2 := Option.elim' 1 (fun _ ↦ 0)
    convert hs_def.preimage_comp f using 1
    ext u; simp only [Function.tupleGraph, mem_ofPred_eq, mem_preimage, Function.comp_apply,
      f, Option.elim'_none]
    have hvec : (u ∘ f) ∘ some = ![u 0] := by
      ext i; fin_cases i; rfl
    rw [hvec]; exact eq_comm
  · simpa [R'] using hs_mem ![x] ⟨y, by simpa [R'] using hy⟩

private lemma finite_not_continuousAt_of_isDefinable_graph (D : OMinimalStructure)
    {g : ℝ → ℝ} (hg : D.IsDefinable {u : Fin 2 → ℝ | u 1 = g (u 0)}) :
    {x : ℝ | ¬ ContinuousAt g x}.Finite := by
  have hdef : (Set.univ : Set ℝ).DefinableFun D.lang (fun v : Fin 1 → ℝ ↦ g (v 0)) := by
    rw [Set.DefinableFun]
    have hlang : (Set.univ : Set ℝ).Definable D.lang {u : Fin 2 → ℝ | u 1 = g (u 0)} :=
      definable_lang_iff.mpr hg
    convert hlang.preimage_comp ![some (0 : Fin 1), none] using 1
    ext v; simp [Function.tupleGraph, eq_comm]
  exact finite_not_continuousAt_of_definableFun hdef

/-! ### 2. Compactification of the Fiber Coordinate -/

private noncomputable def compactifyFiber (y : ℝ) : ℝ := y / (1 + |y|)

private lemma compactifyFiber_mem_Ioo (y : ℝ) : compactifyFiber y ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hpos : 0 < 1 + |y| := by positivity
  rw [compactifyFiber, Set.mem_Ioo, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith [neg_abs_le y, le_abs_self y]

private lemma compactifyFiber_injective : Function.Injective compactifyFiber := by
  intro y₁ y₂ h
  have h1 : 0 < 1 + |y₁| := by positivity
  have h2 : 0 < 1 + |y₂| := by positivity
  rw [compactifyFiber, compactifyFiber, div_eq_div_iff h1.ne' h2.ne'] at h
  rcases le_or_gt 0 y₁ with hy1 | hy1 <;> rcases le_or_gt 0 y₂ with hy2 | hy2
  · rw [abs_of_nonneg hy1, abs_of_nonneg hy2] at h; nlinarith
  · rw [abs_of_nonneg hy1, abs_of_neg hy2] at h
    have hle : y₁ * (1 - y₂) ≥ 0 := mul_nonneg hy1 (by linarith)
    have hlt : y₂ * (1 + y₁) < 0 := mul_neg_of_neg_of_pos hy2 (by linarith)
    linarith
  · rw [abs_of_neg hy1, abs_of_nonneg hy2] at h
    have hlt : y₁ * (1 + y₂) < 0 := mul_neg_of_neg_of_pos hy1 (by linarith)
    have hge : y₂ * (1 - y₁) ≥ 0 := mul_nonneg hy2 (by linarith)
    linarith
  · rw [abs_of_neg hy1, abs_of_neg hy2] at h; nlinarith

private lemma compactifyFiber_eq_iff (y z : ℝ) :
    z = compactifyFiber y ↔
      (0 ≤ y ∧ z * (1 + y) = y) ∨ (y < 0 ∧ z * (1 - y) = y) := by
  have hpos : 0 < 1 + |y| := by positivity
  rw [compactifyFiber, eq_div_iff hpos.ne']
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]; simp [hy, not_lt.mpr hy]
  · rw [abs_of_neg hy]; simp [hy, not_le.mpr hy, sub_eq_add_neg]

private def compactifyLast {n : ℕ} (B : Set (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  {w | ∃ y : ℝ, Fin.snoc (Fin.init w) y ∈ B ∧ w (Fin.last n) = compactifyFiber y}

private lemma isDefinable_compactifyLast {D : OMinimalStructure} {n : ℕ}
    {B : Set (Fin (n + 1) → ℝ)} (hB : D.IsDefinable B) :
    D.IsDefinable (compactifyLast B) := by
  let A₁ : Set (Fin (n + 2) → ℝ) :=
    {u | Fin.snoc (Fin.init (Fin.init u)) (u (Fin.last (n + 1))) ∈ B}
  have hA₁ : D.IsDefinable A₁ := by
    refine (hB.preimage_coord (Fin.lastCases (Fin.last (n + 1))
      fun i ↦ i.castSucc.castSucc)).of_eq (Set.ext fun u ↦ iff_of_eq <| congrArg (· ∈ B) ?_)
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
  let zIdx : Fin (n + 2) := (Fin.last n).castSucc
  let yIdx : Fin (n + 2) := Fin.last (n + 1)
  have hEq1 : D.IsDefinable {u : Fin (n + 2) → ℝ | u zIdx * (1 + u yIdx) = u yIdx} :=
    (IsDefinable.poly_zero D (X zIdx * (1 + X yIdx) - X yIdx)).of_eq
      (by ext u; simp [sub_eq_zero])
  have hEq2 : D.IsDefinable {u : Fin (n + 2) → ℝ | u zIdx * (1 - u yIdx) = u yIdx} :=
    (IsDefinable.poly_zero D (X zIdx * (1 - X yIdx) - X yIdx)).of_eq
      (by ext u; simp [sub_eq_zero])
  have hA₂ : D.IsDefinable {u : Fin (n + 2) → ℝ |
      (0 ≤ u yIdx ∧ u zIdx * (1 + u yIdx) = u yIdx) ∨
      (u yIdx < 0 ∧ u zIdx * (1 - u yIdx) = u yIdx)} :=
    (((IsDefinable.const_le_coord D 0 yIdx).inter hEq1).union
      ((IsDefinable.coord_lt_const D yIdx 0).inter hEq2)).of_eq (by ext u; rfl)
  refine (hA₁.inter hA₂).exists_snoc.of_eq (Set.ext fun w ↦ ?_)
  simp only [compactifyLast, A₁, zIdx, yIdx, mem_ofPred_eq, mem_inter_iff, Fin.init_snoc,
    Fin.snoc_last, Fin.snoc_castSucc, compactifyFiber_eq_iff]

private lemma compactifyLast_fiber_eq {n : ℕ} (B : Set (Fin (n + 1) → ℝ)) (a) :
    {z | Fin.snoc a z ∈ compactifyLast B} = compactifyFiber '' {y | Fin.snoc a y ∈ B} := by
  ext z
  simp only [compactifyLast, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, mem_image]
  exact ⟨fun ⟨y, h, hz⟩ ↦ ⟨y, h, hz.symm⟩, fun ⟨y, h, hz⟩ ↦ ⟨y, h, hz.symm⟩⟩

/-! ### 3. The Good Locus and 1D Local Constancy -/

private def GoodAt {n : ℕ} (B : Set (Fin (n + 2) → ℝ)) : Set (Fin (n + 2) → ℝ) :=
  {u |
    (u ∈ B → ∀ ε₀ > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ ε₀ ∧ ∃ δ > (0 : ℝ),
      ∀ x', u (Fin.last n).castSucc - δ < x' → x' < u (Fin.last n).castSucc + δ →
        ∃ y', u (Fin.last (n + 1)) - ε < y' ∧ y' < u (Fin.last (n + 1)) + ε ∧
          Fin.snoc (Fin.snoc (Fin.init (Fin.init u)) x') y' ∈ B ∧
          ∀ y'', u (Fin.last (n + 1)) - ε < y'' → y'' < u (Fin.last (n + 1)) + ε →
            Fin.snoc (Fin.snoc (Fin.init (Fin.init u)) x') y'' ∈ B → y'' = y') ∧
    (u ∉ B → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ x', u (Fin.last n).castSucc - δ < x' → x' < u (Fin.last n).castSucc + δ →
        ∀ y', u (Fin.last (n + 1)) - ε < y' → y' < u (Fin.last (n + 1)) + ε →
          Fin.snoc (Fin.snoc (Fin.init (Fin.init u)) x') y' ∉ B)}

private def GoodPoint {n : ℕ} (B : Set (Fin (n + 2) → ℝ)) (w : Fin (n + 1) → ℝ) : Prop :=
  ∀ y : ℝ, -1 ≤ y → y ≤ 1 → Fin.snoc w y ∈ GoodAt B

private lemma isDefinable_goodAt {D : OMinimalStructure} {n : ℕ}
    {B : Set (Fin (n + 2) → ℝ)} (hB : D.IsDefinable B) :
    D.IsDefinable (GoodAt B) := by
  have hBmap : ∀ m (p : Fin n → Fin m) (ix iy : Fin m),
      D.IsDefinable {u | Fin.snoc (Fin.snoc (fun i ↦ u (p i)) (u ix)) (u iy) ∈ B} :=
    fun m p ix iy ↦ by
      refine (hB.preimage_coord (Fin.lastCases iy (Fin.lastCases ix p))).of_eq
        (Set.ext fun u ↦ iff_of_eq <| congrArg (· ∈ B) ?_)
      ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i <;> simp
  let p3 : Fin n → Fin (n + 3) := fun i ↦ i.castSucc.castSucc.castSucc
  let p4 : Fin n → Fin (n + 4) := fun i ↦ (p3 i).castSucc
  let p5 : Fin n → Fin (n + 5) := fun i ↦ (p4 i).castSucc
  let p6 : Fin n → Fin (n + 6) := fun i ↦ (p5 i).castSucc
  let p7 : Fin n → Fin (n + 7) := fun i ↦ (p6 i).castSucc
  let iy7 : Fin (n + 7) := (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc.castSucc
  let ie7 : Fin (n + 7) := (Fin.last (n + 3)).castSucc.castSucc.castSucc
  let ix'7 : Fin (n + 7) := (Fin.last (n + 5)).castSucc
  let iy'7 : Fin (n + 7) := Fin.last (n + 6)
  have hUniq : D.IsDefinable {u : Fin (n + 7) → ℝ |
      ∀ y'', u iy7 - u ie7 < y'' → y'' < u iy7 + u ie7 →
        Fin.snoc (Fin.snoc (fun i ↦ u (p7 i)) (u ix'7)) y'' ∈ B → y'' = u iy'7} := by
    let p8 : Fin n → Fin (n + 8) := fun i ↦ (p7 i).castSucc
    have hinner := (((IsDefinable.sub_lt D (n + 8) iy7.castSucc ie7.castSucc
      (Fin.last (n + 7))).imp
      ((IsDefinable.lt_add D (n + 8) (Fin.last (n + 7)) iy7.castSucc ie7.castSucc).imp
        ((hBmap (n + 8) p8 ix'7.castSucc (Fin.last (n + 7))).imp
          (IsDefinable.eq_coord D (Fin.last (n + 7)) iy'7.castSucc))))).forall_snoc
    refine hinner.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, p8]
  have hExY' : D.IsDefinable {u : Fin (n + 6) → ℝ |
      ∃ y', u (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc -
          u (Fin.last (n + 3)).castSucc.castSucc < y' ∧
        y' < u (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc +
          u (Fin.last (n + 3)).castSucc.castSucc ∧
        Fin.snoc (Fin.snoc (fun i ↦ u (p6 i)) (u (Fin.last (n + 5)))) y' ∈ B ∧
        ∀ y'', u (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc -
            u (Fin.last (n + 3)).castSucc.castSucc < y'' →
          y'' < u (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc +
            u (Fin.last (n + 3)).castSucc.castSucc →
          Fin.snoc (Fin.snoc (fun i ↦ u (p6 i)) (u (Fin.last (n + 5)))) y'' ∈ B →
            y'' = y'} := by
    have hcomb := (((IsDefinable.sub_lt D (n + 7) iy7 ie7 iy'7).inter
      (IsDefinable.lt_add D (n + 7) iy'7 iy7 ie7)).inter
      ((hBmap (n + 7) p7 ix'7 iy'7).inter hUniq)).exists_snoc
    refine hcomb.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, iy7, ie7, ix'7, iy'7, p7, p6, Fin.snoc_last,
      Fin.snoc_castSucc, and_assoc]
  have hAllX' : D.IsDefinable {u : Fin (n + 5) → ℝ |
      ∀ x', u (Fin.last n).castSucc.castSucc.castSucc.castSucc - u (Fin.last (n + 4)) < x' →
        x' < u (Fin.last n).castSucc.castSucc.castSucc.castSucc + u (Fin.last (n + 4)) →
        ∃ y', u (Fin.last (n + 1)).castSucc.castSucc.castSucc -
            u (Fin.last (n + 3)).castSucc < y' ∧
          y' < u (Fin.last (n + 1)).castSucc.castSucc.castSucc +
            u (Fin.last (n + 3)).castSucc ∧
          Fin.snoc (Fin.snoc (fun i ↦ u (p5 i)) x') y' ∈ B ∧
          ∀ y'', u (Fin.last (n + 1)).castSucc.castSucc.castSucc -
              u (Fin.last (n + 3)).castSucc < y'' →
            y'' < u (Fin.last (n + 1)).castSucc.castSucc.castSucc +
              u (Fin.last (n + 3)).castSucc →
            Fin.snoc (Fin.snoc (fun i ↦ u (p5 i)) x') y'' ∈ B → y'' = y'} := by
    have hcomb := ((IsDefinable.sub_lt D (n + 6)
      (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
      (Fin.last (n + 4)).castSucc (Fin.last (n + 5))).imp
      ((IsDefinable.lt_add D (n + 6) (Fin.last (n + 5))
        (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
        (Fin.last (n + 4)).castSucc).imp hExY')).forall_snoc
    refine hcomb.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, p6, p5, Fin.snoc_last, Fin.snoc_castSucc]
  have hExDelta : D.IsDefinable {u : Fin (n + 4) → ℝ |
      ∃ δ > (0 : ℝ),
        ∀ x', u (Fin.last n).castSucc.castSucc.castSucc - δ < x' →
          x' < u (Fin.last n).castSucc.castSucc.castSucc + δ →
          ∃ y', u (Fin.last (n + 1)).castSucc.castSucc - u (Fin.last (n + 3)) < y' ∧
            y' < u (Fin.last (n + 1)).castSucc.castSucc + u (Fin.last (n + 3)) ∧
            Fin.snoc (Fin.snoc (fun i ↦ u (p4 i)) x') y' ∈ B ∧
            ∀ y'', u (Fin.last (n + 1)).castSucc.castSucc - u (Fin.last (n + 3)) < y'' →
              y'' < u (Fin.last (n + 1)).castSucc.castSucc + u (Fin.last (n + 3)) →
              Fin.snoc (Fin.snoc (fun i ↦ u (p4 i)) x') y'' ∈ B → y'' = y'} := by
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last (n + 4))).inter hAllX').exists_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, p5, p4, Fin.snoc_last, Fin.snoc_castSucc]
  have hExEps : D.IsDefinable {u : Fin (n + 3) → ℝ |
      ∃ ε > (0 : ℝ), ε ≤ u (Fin.last (n + 2)) ∧ ∃ δ > (0 : ℝ),
        ∀ x', u (Fin.last n).castSucc.castSucc - δ < x' →
          x' < u (Fin.last n).castSucc.castSucc + δ →
          ∃ y', u (Fin.last (n + 1)).castSucc - ε < y' ∧
            y' < u (Fin.last (n + 1)).castSucc + ε ∧
            Fin.snoc (Fin.snoc (fun i ↦ u (p3 i)) x') y' ∈ B ∧
            ∀ y'', u (Fin.last (n + 1)).castSucc - ε < y'' →
              y'' < u (Fin.last (n + 1)).castSucc + ε →
              Fin.snoc (Fin.snoc (fun i ↦ u (p3 i)) x') y'' ∈ B → y'' = y'} := by
    have hcomb := (((IsDefinable.const_lt_coord D 0 (Fin.last (n + 3))).inter
      (IsDefinable.le_coord D (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc)).inter
        hExDelta).exists_snoc
    refine hcomb.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, p4, p3, Fin.snoc_last, Fin.snoc_castSucc, and_assoc]
  have hBranch1 : D.IsDefinable {u : Fin (n + 2) → ℝ |
      u ∈ B → ∀ ε₀ > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ ε₀ ∧ ∃ δ > (0 : ℝ),
        ∀ x', u (Fin.last n).castSucc - δ < x' → x' < u (Fin.last n).castSucc + δ →
          ∃ y', u (Fin.last (n + 1)) - ε < y' ∧ y' < u (Fin.last (n + 1)) + ε ∧
            Fin.snoc (Fin.snoc (Fin.init (Fin.init u)) x') y' ∈ B ∧
            ∀ y'', u (Fin.last (n + 1)) - ε < y'' → y'' < u (Fin.last (n + 1)) + ε →
              Fin.snoc (Fin.snoc (Fin.init (Fin.init u)) x') y'' ∈ B → y'' = y'} := by
    have hAllE0 := ((IsDefinable.const_lt_coord D 0 (Fin.last (n + 2))).imp hExEps).forall_snoc
    refine (hB.imp hAllE0).of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, p3, Fin.snoc_last, Fin.snoc_castSucc]; rfl
  have hAllY'2 : D.IsDefinable {u : Fin (n + 5) → ℝ |
      ∀ y', u (Fin.last (n + 1)).castSucc.castSucc.castSucc -
          u (Fin.last (n + 3)).castSucc < y' →
        y' < u (Fin.last (n + 1)).castSucc.castSucc.castSucc +
          u (Fin.last (n + 3)).castSucc →
        Fin.snoc (Fin.snoc (fun i ↦ u (p5 i)) (u (Fin.last (n + 4)))) y' ∉ B} := by
    have hcomb := ((IsDefinable.sub_lt D (n + 6)
      (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc
      (Fin.last (n + 3)).castSucc.castSucc (Fin.last (n + 5))).imp
      ((IsDefinable.lt_add D (n + 6) (Fin.last (n + 5))
        (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc
        (Fin.last (n + 3)).castSucc.castSucc).imp
        (hBmap (n + 6) p6 (Fin.last (n + 4)).castSucc (Fin.last (n + 5))).compl)).forall_snoc
    refine hcomb.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_compl_iff, p6, p5, Fin.snoc_last, Fin.snoc_castSucc]
  have hAllX'2 : D.IsDefinable {u : Fin (n + 4) → ℝ |
      ∀ x', u (Fin.last n).castSucc.castSucc.castSucc - u (Fin.last (n + 2)).castSucc < x' →
        x' < u (Fin.last n).castSucc.castSucc.castSucc + u (Fin.last (n + 2)).castSucc →
        ∀ y', u (Fin.last (n + 1)).castSucc.castSucc - u (Fin.last (n + 3)) < y' →
          y' < u (Fin.last (n + 1)).castSucc.castSucc + u (Fin.last (n + 3)) →
          Fin.snoc (Fin.snoc (fun i ↦ u (p4 i)) x') y' ∉ B} := by
    have hcomb := ((IsDefinable.sub_lt D (n + 5)
      (Fin.last n).castSucc.castSucc.castSucc.castSucc
      (Fin.last (n + 2)).castSucc.castSucc (Fin.last (n + 4))).imp
      ((IsDefinable.lt_add D (n + 5) (Fin.last (n + 4))
        (Fin.last n).castSucc.castSucc.castSucc.castSucc
        (Fin.last (n + 2)).castSucc.castSucc).imp hAllY'2)).forall_snoc
    refine hcomb.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, p5, p4, Fin.snoc_last, Fin.snoc_castSucc]
  have hExEps2 : D.IsDefinable {u : Fin (n + 3) → ℝ |
      ∃ ε > (0 : ℝ),
        ∀ x', u (Fin.last n).castSucc.castSucc - u (Fin.last (n + 2)) < x' →
          x' < u (Fin.last n).castSucc.castSucc + u (Fin.last (n + 2)) →
          ∀ y', u (Fin.last (n + 1)).castSucc - ε < y' →
            y' < u (Fin.last (n + 1)).castSucc + ε →
            Fin.snoc (Fin.snoc (fun i ↦ u (p3 i)) x') y' ∉ B} := by
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last (n + 3))).inter hAllX'2).exists_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, p4, p3, Fin.snoc_last, Fin.snoc_castSucc]
  have hBranch2 : D.IsDefinable {u : Fin (n + 2) → ℝ |
      u ∉ B → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
        ∀ x', u (Fin.last n).castSucc - δ < x' → x' < u (Fin.last n).castSucc + δ →
          ∀ y', u (Fin.last (n + 1)) - ε < y' → y' < u (Fin.last (n + 1)) + ε →
            Fin.snoc (Fin.snoc (Fin.init (Fin.init u)) x') y' ∉ B} := by
    have hExDelta2 :=
      ((IsDefinable.const_lt_coord D 0 (Fin.last (n + 2))).inter hExEps2).exists_snoc
    refine (hB.compl.imp hExDelta2).of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, p3, Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  exact (hBranch1.inter hBranch2).of_eq (by ext u; rfl)

private lemma isDefinable_goodPoint {D : OMinimalStructure} {n : ℕ}
    {B : Set (Fin (n + 2) → ℝ)} (hB : D.IsDefinable B) :
    D.IsDefinable {w : Fin (n + 1) → ℝ | GoodPoint B w} := by
  have hAllY := ((IsDefinable.const_le_coord D (-1) (Fin.last (n + 1))).imp
    ((IsDefinable.coord_le_const D (Fin.last (n + 1)) 1).imp
      (isDefinable_goodAt hB))).forall_snoc
  refine hAllY.of_eq (Set.ext fun w ↦ ?_)
  simp only [GoodPoint, mem_ofPred_eq, Fin.snoc_last]

private lemma goodAt_zero_iff (C : Set (Fin 2 → ℝ)) (x y : ℝ) :
    ![x, y] ∈ GoodAt (n := 0) C ↔
      (![x, y] ∈ C → ∀ ε₀ > (0 : ℝ), ∃ ε > (0 : ℝ),
        ε ≤ ε₀ ∧ ∃ δ > (0 : ℝ), ∀ x', x - δ < x' → x' < x + δ →
          ∃ y', y - ε < y' ∧ y' < y + ε ∧ ![x', y'] ∈ C ∧
            ∀ y'', y - ε < y'' → y'' < y + ε → ![x', y''] ∈ C → y'' = y') ∧
      (![x, y] ∉ C → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
        ∀ x', x - δ < x' → x' < x + δ →
          ∀ y', y - ε < y' → y' < y + ε → ![x', y'] ∉ C) := by
  have hsnoc2 : ∀ u v : ℝ,
      Fin.snoc (Fin.snoc (Fin.init (Fin.init (![x, y] : Fin 2 → ℝ))) u) v = ![u, v] :=
    fun u v ↦ by ext i; fin_cases i <;> simp [Fin.snoc]
  simp only [GoodAt, mem_ofPred_eq, hsnoc2, Fin.last_zero, Fin.castSucc_zero,
    Matrix.cons_val_zero, show (Fin.last 1 : Fin 2) = 1 from rfl, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private lemma goodPoint_zero_iff (C : Set (Fin 2 → ℝ)) (x : ℝ) :
    GoodPoint (n := 0) C ![x] ↔
      ∀ y : ℝ, -1 ≤ y → y ≤ 1 → ![x, y] ∈ GoodAt (n := 0) C := by
  have hsnoc1 : ∀ y : ℝ, Fin.snoc (![x] : Fin 1 → ℝ) y = ![x, y] := fun y ↦ by
    ext i; fin_cases i <;> rfl
  simp only [GoodPoint, hsnoc1]

private lemma goodPoint_snoc_iff {n : ℕ} (B : Set (Fin (n + 2) → ℝ)) (a) (x : ℝ) :
    GoodPoint B (Fin.snoc a x) ↔
      GoodPoint (n := 0) {u | Fin.snoc (Fin.snoc a (u 0)) (u 1) ∈ B} ![x] := by
  rw [goodPoint_zero_iff]
  refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [goodAt_zero_iff]
  simp only [GoodAt, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma finite_not_goodPoint_zero (D : OMinimalStructure)
    {C : Set (Fin 2 → ℝ)} (hC : D.IsDefinable C)
    (hfin : ∀ x : ℝ, {y : ℝ | ![x, y] ∈ C}.Finite) :
    {x : ℝ | ¬ GoodPoint (n := 0) C ![x]}.Finite := by
  classical
  have hBad_def : D.IsDefinable {v : Fin 1 → ℝ | ¬ GoodPoint (n := 0) C v} :=
    (isDefinable_goodPoint hC).compl
  have hBad_o : ({x : ℝ | ¬ GoodPoint (n := 0) C ![x]}).IsFiniteUnionOfPointsAndIntervals :=
    hBad_def.isFiniteUnionOfPointsAndIntervals_fin_one
  by_contra hinf
  obtain ⟨a, b, hab, hIoo⟩ := hBad_o.infinite_iff_exists_Ioo_subset.mp hinf
  let R : Set (Fin 2 → ℝ) := {u | -1 ≤ u 1 ∧ u 1 ≤ 1 ∧ u ∉ GoodAt (n := 0) C}
  have hR : D.IsDefinable R :=
    (((IsDefinable.const_le_coord D (-1) 1).inter (IsDefinable.coord_le_const D 1 1)).inter
      (isDefinable_goodAt hC).compl).of_eq (by ext u; simp [R, and_assoc])
  obtain ⟨g, hg_def, hg_mem⟩ := exists_unary_skolem_definable D hR
  -- Define nearest neighbors `hUp` above `g` and `hDn` below `g` in `C`.
  let S_up : Set ℝ := {x | ∃ y : ℝ, g x < y ∧ ![x, y] ∈ C}
  let S_dn : Set ℝ := {x | ∃ y : ℝ, y < g x ∧ ![x, y] ∈ C}
  have hfinUp : ∀ x : ℝ, ({y : ℝ | g x < y ∧ ![x, y] ∈ C}).Finite :=
    fun x ↦ (hfin x).subset fun _ h ↦ h.2
  have hfinDn : ∀ x : ℝ, ({y : ℝ | y < g x ∧ ![x, y] ∈ C}).Finite :=
    fun x ↦ (hfin x).subset fun _ h ↦ h.2
  let hUp : ℝ → ℝ := fun x ↦
    if h : x ∈ S_up then
      (hfinUp x).toFinset.min' (let ⟨y, hy⟩ := h; ⟨y, (hfinUp x).mem_toFinset.mpr hy⟩)
    else g x + 1
  let hDn : ℝ → ℝ := fun x ↦
    if h : x ∈ S_dn then
      (hfinDn x).toFinset.max' (let ⟨y, hy⟩ := h; ⟨y, (hfinDn x).mem_toFinset.mpr hy⟩)
    else g x - 1
  have hg_lt_hUp : ∀ x, g x < hUp x := fun x ↦ by
    dsimp only [hUp]; split_ifs with hx
    · exact ((hfinUp x).mem_toFinset.mp (Finset.min'_mem _ _)).1
    · linarith
  have hDn_lt_g : ∀ x, hDn x < g x := fun x ↦ by
    dsimp only [hDn]; split_ifs with hx
    · exact ((hfinDn x).mem_toFinset.mp (Finset.max'_mem _ _)).1
    · linarith
  have hBetween_eq : ∀ x y, hDn x < y → y < hUp x → ![x, y] ∈ C → y = g x :=
    fun x y h1 h2 hC ↦ by
    rcases lt_trichotomy y (g x) with hlt | heq | hgt
    · have hx : x ∈ S_dn := ⟨y, hlt, hC⟩
      have hle : y ≤ hDn x := by
        dsimp only [hDn]; rw [dite_eq_left hx]
        exact Finset.le_max' _ _ ((hfinDn x).mem_toFinset.mpr ⟨hlt, hC⟩)
      linarith
    · exact heq
    · have hx : x ∈ S_up := ⟨y, hgt, hC⟩
      have hle : hUp x ≤ y := by
        dsimp only [hUp]; rw [dite_eq_left hx]
        exact Finset.min'_le _ _ ((hfinUp x).mem_toFinset.mpr ⟨hgt, hC⟩)
      linarith
  have hsn : ∀ (v : Fin 1 → ℝ) (t : ℝ), Fin.snoc v t = ![v 0, t] :=
    fun v t ↦ by ext i; fin_cases i <;> rfl
  have hS_in_def : D.IsDefinable {v : Fin 1 → ℝ | ![v 0, g (v 0)] ∈ C} := by
    refine (hg_def.inter hC).exists_snoc.of_eq (Set.ext fun v ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, hsn, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨t, ht, hCt⟩ ↦ ht ▸ hCt, fun hCv ↦ ⟨g (v 0), rfl, hCv⟩⟩
  have hC0 : ∀ (m : ℕ) (i j : Fin m), D.IsDefinable {u : Fin m → ℝ | ![u i, u j] ∈ C} :=
    fun m i j ↦ (hC.preimage_coord ![i, j]).of_eq (by
      ext u; exact iff_of_eq (congrArg (· ∈ C) (by ext k; fin_cases k <;> rfl)))
  have hC02 := hC0 3 0 2; have hC01 := hC0 3 0 1; have hC03 := hC0 4 0 3
  have hg02 : D.IsDefinable {u : Fin 3 → ℝ | u 2 = g (u 0)} :=
    (hg_def.preimage_coord ![0, 2]).of_eq (by ext u; simp)
  have hSup_def : D.IsDefinable {u : Fin 2 → ℝ | u 0 ∈ S_up} := by
    have h1 : D.IsDefinable {u : Fin 2 → ℝ | ∃ y : ℝ, u 1 < y ∧ ![u 0, y] ∈ C} :=
      ((IsDefinable.lt_coord D 1 2).inter hC02).exists_snoc.of_eq (by ext u; rfl)
    have h2 : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ S_up} := by
      refine (hg_def.inter h1).exists_snoc.of_eq (Set.ext fun v ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, hsn, Matrix.cons_val_zero, Matrix.cons_val_one, S_up]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ht ▸ h, fun h ↦ ⟨g (v 0), rfl, h⟩⟩
    exact (h2.preimage_coord ![0]).of_eq (by ext u; simp)
  have hSdn_def : D.IsDefinable {u : Fin 2 → ℝ | u 0 ∈ S_dn} := by
    have h1 : D.IsDefinable {u : Fin 2 → ℝ | ∃ y : ℝ, y < u 1 ∧ ![u 0, y] ∈ C} :=
      ((IsDefinable.lt_coord D 2 1).inter hC02).exists_snoc.of_eq (by ext u; rfl)
    have h2 : D.IsDefinable {v : Fin 1 → ℝ | v 0 ∈ S_dn} := by
      refine (hg_def.inter h1).exists_snoc.of_eq (Set.ext fun v ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, hsn, Matrix.cons_val_zero, Matrix.cons_val_one, S_dn]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ht ▸ h, fun h ↦ ⟨g (v 0), rfl, h⟩⟩
    exact (h2.preimage_coord ![0]).of_eq (by ext u; simp)
  have hUp_def : D.IsDefinable {u : Fin 2 → ℝ | u 1 = hUp (u 0)} := by
    have hMin : D.IsDefinable {u : Fin 3 → ℝ |
        u 2 < u 1 ∧ ![u 0, u 1] ∈ C ∧ ∀ y, u 2 < y → ![u 0, y] ∈ C → u 1 ≤ y} := by
      have hAll := ((IsDefinable.lt_coord D 2 3).imp
        (hC03.imp (IsDefinable.le_coord D 1 3))).forall_snoc
      refine ((IsDefinable.lt_coord D 2 1).inter (hC01.inter hAll)).of_eq (Set.ext fun u ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff]; rfl
    have hIn : D.IsDefinable {u : Fin 2 → ℝ |
        g (u 0) < u 1 ∧ ![u 0, u 1] ∈ C ∧
          ∀ y, g (u 0) < y → ![u 0, y] ∈ C → u 1 ≤ y} := by
      refine (hg02.inter hMin).exists_snoc.of_eq (Set.ext fun u ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, show (2 : Fin 3) = Fin.last 2 from rfl,
        Fin.snoc_last, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ht ▸ h, fun h ↦ ⟨g (u 0), rfl, h⟩⟩
    have hEqPlus : D.IsDefinable {u : Fin 3 → ℝ | u 1 = u 2 + 1} :=
      (IsDefinable.poly_zero D (X 1 - (X 2 + 1))).of_eq (by ext u; simp [sub_eq_zero])
    have hOut : D.IsDefinable {u : Fin 2 → ℝ | u 1 = g (u 0) + 1} := by
      refine (hg02.inter hEqPlus).exists_snoc.of_eq (Set.ext fun u ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, show (2 : Fin 3) = Fin.last 2 from rfl,
        Fin.snoc_last, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ht ▸ h, fun h ↦ ⟨g (u 0), rfl, h⟩⟩
    refine ((hSup_def.inter hIn).union (hSup_def.compl.inter hOut)).of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, hUp]
    by_cases hx : u 0 ∈ S_up
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false, ↓reduceDIte]
      have hne : (hfinUp (u 0)).toFinset.Nonempty :=
        let ⟨y, hy⟩ := hx; ⟨y, (hfinUp (u 0)).mem_toFinset.mpr hy⟩
      have hmem := (hfinUp (u 0)).mem_toFinset.mp (Finset.min'_mem _ hne)
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ le_antisymm (h3 _ hmem.1 hmem.2)
          (Finset.min'_le _ _ ((hfinUp (u 0)).mem_toFinset.mpr ⟨h1, h2⟩)),
        fun heq ↦ heq ▸ ⟨hmem.1, hmem.2, fun y hy1 hy2 ↦
          Finset.min'_le _ _ ((hfinUp (u 0)).mem_toFinset.mpr ⟨hy1, hy2⟩)⟩⟩
    · simp [hx]
  have hDn_def : D.IsDefinable {u : Fin 2 → ℝ | u 1 = hDn (u 0)} := by
    have hMax : D.IsDefinable {u : Fin 3 → ℝ |
        u 1 < u 2 ∧ ![u 0, u 1] ∈ C ∧ ∀ y, y < u 2 → ![u 0, y] ∈ C → y ≤ u 1} := by
      have hAll := ((IsDefinable.lt_coord D 3 2).imp
        (hC03.imp (IsDefinable.le_coord D 3 1))).forall_snoc
      refine ((IsDefinable.lt_coord D 1 2).inter (hC01.inter hAll)).of_eq (Set.ext fun u ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff]; rfl
    have hIn : D.IsDefinable {u : Fin 2 → ℝ |
        u 1 < g (u 0) ∧ ![u 0, u 1] ∈ C ∧
          ∀ y, y < g (u 0) → ![u 0, y] ∈ C → y ≤ u 1} := by
      refine (hg02.inter hMax).exists_snoc.of_eq (Set.ext fun u ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, show (2 : Fin 3) = Fin.last 2 from rfl,
        Fin.snoc_last, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ht ▸ h, fun h ↦ ⟨g (u 0), rfl, h⟩⟩
    have hEqMinus : D.IsDefinable {u : Fin 3 → ℝ | u 1 = u 2 - 1} :=
      (IsDefinable.poly_zero D (X 1 - (X 2 - 1))).of_eq (by ext u; simp [sub_eq_zero])
    have hOut : D.IsDefinable {u : Fin 2 → ℝ | u 1 = g (u 0) - 1} := by
      refine (hg02.inter hEqMinus).exists_snoc.of_eq (Set.ext fun u ↦ ?_)
      simp only [mem_ofPred_eq, mem_inter_iff, show (2 : Fin 3) = Fin.last 2 from rfl,
        Fin.snoc_last, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ht ▸ h, fun h ↦ ⟨g (u 0), rfl, h⟩⟩
    refine ((hSdn_def.inter hIn).union (hSdn_def.compl.inter hOut)).of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, hDn]
    by_cases hx : u 0 ∈ S_dn
    · simp only [hx, true_and, not_true_eq_false, false_and, or_false, ↓reduceDIte]
      have hne : (hfinDn (u 0)).toFinset.Nonempty :=
        let ⟨y, hy⟩ := hx; ⟨y, (hfinDn (u 0)).mem_toFinset.mpr hy⟩
      have hmem := (hfinDn (u 0)).mem_toFinset.mp (Finset.max'_mem _ hne)
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ le_antisymm
          (Finset.le_max' _ _ ((hfinDn (u 0)).mem_toFinset.mpr ⟨h1, h2⟩)) (h3 _ hmem.1 hmem.2),
        fun heq ↦ heq ▸ ⟨hmem.1, hmem.2, fun y hy1 hy2 ↦
          Finset.le_max' _ _ ((hfinDn (u 0)).mem_toFinset.mpr ⟨hy1, hy2⟩)⟩⟩
    · simp [hx]
  let S_in : Set ℝ := {x | ![x, g x] ∈ C}
  have hS_in_fr : (frontier S_in).Finite :=
    hS_in_def.isFiniteUnionOfPointsAndIntervals_fin_one.finite_frontier
  have hFbad : ({x | ¬ ContinuousAt g x} ∪ {x | ¬ ContinuousAt hUp x} ∪
      {x | ¬ ContinuousAt hDn x} ∪ frontier S_in).Finite :=
    (((finite_not_continuousAt_of_isDefinable_graph D hg_def).union
      (finite_not_continuousAt_of_isDefinable_graph D hUp_def)).union
      (finite_not_continuousAt_of_isDefinable_graph D hDn_def)).union hS_in_fr
  obtain ⟨x₀, hx₀_Ioo, hx₀_good⟩ := ((Set.Ioo_infinite hab).sdiff hFbad).nonempty
  have hg_cont : ContinuousAt g x₀ := not_not.mp fun h ↦ hx₀_good (Or.inl (Or.inl (Or.inl h)))
  have hUp_cont : ContinuousAt hUp x₀ :=
    not_not.mp fun h ↦ hx₀_good (Or.inl (Or.inl (Or.inr h)))
  have hDn_cont : ContinuousAt hDn x₀ := not_not.mp fun h ↦ hx₀_good (Or.inl (Or.inr h))
  have hx₀_nfr : x₀ ∉ frontier S_in := fun h ↦ hx₀_good (Or.inr h)
  have hx₀_bad : ¬ GoodPoint (n := 0) C ![x₀] := hIoo hx₀_Ioo
  have hEx_bad : ∃ y : ℝ, ![x₀, y] ∈ R := by
    rw [goodPoint_zero_iff] at hx₀_bad; push Not at hx₀_bad
    obtain ⟨y, hy1, hy2, hfail⟩ := hx₀_bad; exact ⟨y, hy1, hy2, hfail⟩
  have hg_bad : ![x₀, g x₀] ∉ GoodAt (n := 0) C := (hg_mem x₀ hEx_bad).2.2
  rw [goodAt_zero_iff] at hg_bad
  have hgap : 0 < min (g x₀ - hDn x₀) (hUp x₀ - g x₀) / 2 :=
    half_pos (lt_min (sub_pos.mpr (hDn_lt_g x₀)) (sub_pos.mpr (hg_lt_hUp x₀)))
  have hContDelta : ∀ ε > (0 : ℝ), ε ≤ min (g x₀ - hDn x₀) (hUp x₀ - g x₀) / 2 →
      ∃ δ₁ > (0 : ℝ), ∀ x', x₀ - δ₁ < x' → x' < x₀ + δ₁ →
        g x₀ - ε < g x' ∧ g x' < g x₀ + ε ∧
          hDn x' < g x₀ - ε ∧ g x₀ + ε < hUp x' := by
    intro ε hε hε_le
    have hDn_lt : hDn x₀ < g x₀ - ε := by
      have hm := min_le_left (g x₀ - hDn x₀) (hUp x₀ - g x₀); linarith [hDn_lt_g x₀]
    have hUp_gt : g x₀ + ε < hUp x₀ := by
      have hm := min_le_right (g x₀ - hDn x₀) (hUp x₀ - g x₀); linarith [hg_lt_hUp x₀]
    have hnhds : ∀ᶠ x' in nhds x₀,
        g x₀ - ε < g x' ∧ g x' < g x₀ + ε ∧
          hDn x' < g x₀ - ε ∧ g x₀ + ε < hUp x' :=
      ((hg_cont.eventually (Ioo_mem_nhds (by linarith) (by linarith))).and
        ((hDn_cont.eventually (Iio_mem_nhds hDn_lt)).and
          (hUp_cont.eventually (Ioi_mem_nhds hUp_gt)))).mono fun x' ⟨⟨h1, h2⟩, h3, h4⟩ ↦
        ⟨h1, h2, h3, h4⟩
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine ⟨δ₁, hδ₁, fun x' hx1 hx2 ↦ hball ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine hg_bad ⟨fun hIn ε₀ hε₀ ↦ ?_, fun hOut ↦ ?_⟩
  · have hx₀_int : x₀ ∈ interior S_in := by
      by_contra hni; exact hx₀_nfr ⟨subset_closure hIn, hni⟩
    obtain ⟨δ₂, hδ₂, hsub⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
    let ε : ℝ := min (min (g x₀ - hDn x₀) (hUp x₀ - g x₀) / 2) ε₀
    have hε_pos : 0 < ε := lt_min hgap hε₀
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hContDelta ε hε_pos (min_le_left _ _)
    refine ⟨ε, hε_pos, min_le_right _ _, min δ₁ δ₂, lt_min hδ₁ hδ₂,
      fun x' hx1 hx2 ↦ ?_⟩
    have hx'_1 : x₀ - δ₁ < x' ∧ x' < x₀ + δ₁ :=
      ⟨by linarith [min_le_left δ₁ δ₂, hx1], by linarith [min_le_left δ₁ δ₂, hx2]⟩
    have hx'_2 : x' ∈ Metric.ball x₀ δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right δ₁ δ₂, hx1, hx2]
    obtain ⟨hg1, hg2, hdn', hup'⟩ := hδ₁_prop x' hx'_1.1 hx'_1.2
    refine ⟨g x', hg1, hg2, hsub hx'_2, fun y'' hy1 hy2 hCy'' ↦
      hBetween_eq x' y'' (hdn'.trans hy1) (hy2.trans hup') hCy''⟩
  · have hx₀_int : x₀ ∈ interior S_inᶜ := by
      rw [interior_compl]
      intro hcl; exact hx₀_nfr ⟨hcl, fun hi ↦ hOut (interior_subset hi : x₀ ∈ S_in)⟩
    obtain ⟨δ₂, hδ₂, hsub⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
    let ε : ℝ := min (g x₀ - hDn x₀) (hUp x₀ - g x₀) / 2
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hContDelta ε hgap le_rfl
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ε, hgap,
      fun x' hx1 hx2 y' hy1 hy2 hCy' ↦ ?_⟩
    have hx'_1 : x₀ - δ₁ < x' ∧ x' < x₀ + δ₁ :=
      ⟨by linarith [min_le_left δ₁ δ₂, hx1], by linarith [min_le_left δ₁ δ₂, hx2]⟩
    have hx'_2 : x' ∈ Metric.ball x₀ δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right δ₁ δ₂, hx1, hx2]
    obtain ⟨_, _, hdn', hup'⟩ := hδ₁_prop x' hx'_1.1 hx'_1.2
    have hy'_eq : y' = g x' := hBetween_eq x' y' (hdn'.trans hy1) (hy2.trans hup') hCy'
    have hx'_not : ![x', g x'] ∉ C := hsub hx'_2
    exact hx'_not (hy'_eq ▸ hCy')

private lemma locally_constant_encard_at_goodPoint {C : Set (Fin 2 → ℝ)}
    (hbound : ∀ x y : ℝ, ![x, y] ∈ C → y ∈ Set.Ioo (-1 : ℝ) 1)
    (hfin : ∀ x : ℝ, {y : ℝ | ![x, y] ∈ C}.Finite)
    {x₀ : ℝ} (hgood : GoodPoint (n := 0) C ![x₀]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x' : ℝ, x₀ - δ < x' → x' < x₀ + δ →
      {y : ℝ | ![x', y] ∈ C}.encard = {y : ℝ | ![x₀, y] ∈ C}.encard := by
  classical
  rw [goodPoint_zero_iff] at hgood
  let F₀ : Finset ℝ := (hfin x₀).toFinset
  have hF₀_mem : ∀ y, y ∈ F₀ ↔ ![x₀, y] ∈ C := fun y ↦ (hfin x₀).mem_toFinset
  let pairs : Finset (ℝ × ℝ) := (F₀ ×ˢ F₀).filter (fun p ↦ p.1 ≠ p.2)
  let distFn : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2|
  let ε₀ : ℝ :=
    if hne : pairs.Nonempty then (pairs.image distFn).min' (hne.image distFn) / 2 else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]; split_ifs with hne
    · refine half_pos ?_
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image distFn))
      rw [← hpeq]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · exact one_pos
  have hε₀_sep : ∀ y₁ ∈ F₀, ∀ y₂ ∈ F₀, y₁ ≠ y₂ → 2 * ε₀ ≤ |y₁ - y₂| := fun y₁ hy₁ y₂ hy₂ hne ↦ by
    have hmem : (y₁, y₂) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩, hne⟩
    have hnon : pairs.Nonempty := ⟨(y₁, y₂), hmem⟩
    dsimp only [ε₀]; rw [dite_eq_left hnon, mul_div_cancel₀ _ two_ne_zero]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem distFn hmem)
  have hChoice : ∀ y : F₀, ∃ p : ℝ × ℝ, 0 < p.1 ∧ p.1 ≤ ε₀ ∧ 0 < p.2 ∧
      ∀ x' : ℝ, x₀ - p.2 < x' → x' < x₀ + p.2 →
        ∃ y' : ℝ, y.val - p.1 < y' ∧ y' < y.val + p.1 ∧ ![x', y'] ∈ C ∧
          ∀ y'', y.val - p.1 < y'' → y'' < y.val + p.1 → ![x', y''] ∈ C → y'' = y' := fun y ↦ by
    have hyIoo := hbound x₀ y.val ((hF₀_mem y.val).mp y.property)
    have hGA := (goodAt_zero_iff C x₀ y.val).mp (hgood y.val hyIoo.1.le hyIoo.2.le)
    obtain ⟨ε, hε1, hε2, δ, hδ, hprop⟩ := hGA.1 ((hF₀_mem y.val).mp y.property) ε₀ hε₀_pos
    exact ⟨(ε, δ), hε1, hε2, hδ, hprop⟩
  choose pF hpF_e1 hpF_e2 hpF_d hpF_prop using hChoice
  let U : Set ℝ := ⋃ y : F₀, Set.Ioo (y.val - (pF y).1) (y.val + (pF y).1)
  have hK_comp : IsCompact (Set.Icc (-1 : ℝ) 1 \ U) :=
    isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
  have hK_cover : ∀ z ∈ Set.Icc (-1 : ℝ) 1 \ U,
      ∃ q : ℝ × ℝ, 0 < q.1 ∧ 0 < q.2 ∧
        ∀ x' : ℝ, x₀ - q.1 < x' → x' < x₀ + q.1 →
          ∀ y' : ℝ, z - q.2 < y' → y' < z + q.2 → ![x', y'] ∉ C := by
    intro z ⟨hzIcc, hzU⟩
    have hzNot : ![x₀, z] ∉ C := fun hCz ↦ by
      have hzF : z ∈ F₀ := (hF₀_mem z).mpr hCz
      exact hzU (Set.mem_iUnion.mpr ⟨⟨z, hzF⟩, by linarith [hpF_e1 ⟨z, hzF⟩],
        by linarith [hpF_e1 ⟨z, hzF⟩]⟩)
    have hGA := (goodAt_zero_iff C x₀ z).mp (hgood z hzIcc.1 hzIcc.2)
    obtain ⟨δ, hδ, ε, hε, hprop⟩ := hGA.2 hzNot
    exact ⟨(δ, ε), hδ, hε, hprop⟩
  let qK : ℝ → ℝ × ℝ := fun z ↦
    if h : z ∈ Set.Icc (-1 : ℝ) 1 \ U then (hK_cover z h).choose else (1, 1)
  have hqK_d : ∀ z, 0 < (qK z).1 := fun z ↦ by
    dsimp only [qK]; split_ifs with h
    · exact (hK_cover z h).choose_spec.1
    · exact one_pos
  have hqK_e : ∀ z, 0 < (qK z).2 := fun z ↦ by
    dsimp only [qK]; split_ifs with h
    · exact (hK_cover z h).choose_spec.2.1
    · exact one_pos
  have hqK_prop : ∀ z (h : z ∈ Set.Icc (-1 : ℝ) 1 \ U) x',
      x₀ - (qK z).1 < x' → x' < x₀ + (qK z).1 →
      ∀ y', z - (qK z).2 < y' → y' < z + (qK z).2 → ![x', y'] ∉ C := fun z h ↦ by
    dsimp only [qK]; rw [dite_eq_left h]; exact (hK_cover z h).choose_spec.2.2
  obtain ⟨tK, htK_sub, htK_fin, htK_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun z _ ↦ isOpen_Ioo (a := z - (qK z).2) (b := z + (qK z).2))
    (fun z hz ↦ Set.mem_biUnion hz ⟨by linarith [hqK_e z], by linarith [hqK_e z]⟩)
  let dSet : Finset ℝ :=
    {1} ∪ (F₀.attach.image fun y ↦ (pF y).2) ∪ (htK_fin.toFinset.image fun z ↦ (qK z).1)
  have hdSet_ne : dSet.Nonempty := ⟨1, by simp [dSet]⟩
  let δ : ℝ := dSet.min' hdSet_ne
  have hδ_pos : 0 < δ := by
    obtain hmem := Finset.min'_mem dSet hdSet_ne
    simp only [dSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hmem
    rcases hmem with (h1 | ⟨y, _, hy⟩) | ⟨z, _, hz⟩
    · linarith
    · dsimp only [δ, dSet]; rw [← hy]; exact hpF_d y
    · dsimp only [δ, dSet]; rw [← hz]; exact hqK_d z
  have hδ_le_F : ∀ y : F₀, δ ≤ (pF y).2 := fun y ↦
    Finset.min'_le dSet _ (by
      simp only [dSet, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
      exact Or.inl (Or.inr ⟨y, rfl⟩))
  have hδ_le_K : ∀ z ∈ tK, δ ≤ (qK z).1 := fun z hz ↦
    Finset.min'_le dSet _ (by
      simp only [dSet, Finset.mem_union, Finset.mem_image, htK_fin.mem_toFinset]
      exact Or.inr ⟨z, hz, rfl⟩)
  refine ⟨δ, hδ_pos, fun x' hx1 hx2 ↦ ?_⟩
  have hex : ∀ y : F₀, ∃ y' : ℝ,
      y.val - (pF y).1 < y' ∧ y' < y.val + (pF y).1 ∧ ![x', y'] ∈ C ∧
        ∀ y'', y.val - (pF y).1 < y'' → y'' < y.val + (pF y).1 → ![x', y''] ∈ C → y'' = y' :=
    fun y ↦ hpF_prop y x' (by linarith [hδ_le_F y]) (by linarith [hδ_le_F y])
  let φ : F₀ → {y' : ℝ | ![x', y'] ∈ C} :=
    fun y ↦ ⟨(hex y).choose, (hex y).choose_spec.2.2.1⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun ⟨y', hy'⟩ ↦ ?_⟩
    · by_contra hne
      have hval : (hex y₁).choose = (hex y₂).choose := congrArg Subtype.val heq
      have h1 := (hex y₁).choose_spec
      have h2 := (hex y₂).choose_spec
      have hsep := hε₀_sep y₁.val y₁.property y₂.val y₂.property (fun h ↦ hne (Subtype.ext h))
      have habs1 : |y₁.val - (hex y₁).choose| < ε₀ :=
        (abs_lt.mpr ⟨by linarith [h1.2.1], by linarith [h1.1]⟩).trans_le (hpF_e2 y₁)
      have habs2 : |(hex y₁).choose - y₂.val| < ε₀ := by
        rw [hval]
        exact (abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2.1]⟩).trans_le (hpF_e2 y₂)
      have htri := abs_sub_le y₁.val (hex y₁).choose y₂.val
      linarith
    · have hy'Ioo := hbound x' y' hy'
      have hy'U : y' ∈ U := by
        by_contra hnotU
        have hy'K : y' ∈ Set.Icc (-1 : ℝ) 1 \ U := ⟨⟨hy'Ioo.1.le, hy'Ioo.2.le⟩, hnotU⟩
        obtain ⟨z, hz, hy'z⟩ := Set.mem_iUnion₂.mp (htK_cov hy'K)
        exact hqK_prop z (htK_sub hz) x' (by linarith [hδ_le_K z hz])
          (by linarith [hδ_le_K z hz]) y' hy'z.1 hy'z.2 hy'
      obtain ⟨y, hy1, hy2⟩ := Set.mem_iUnion.mp hy'U
      refine ⟨y, Subtype.ext ?_⟩
      exact ((hex y).choose_spec.2.2.2 y' hy1 hy2 hy').symm
  have hcard_eq : ({y : ℝ | ![x', y] ∈ C}).encard = (F₀ : Set ℝ).encard := by
    rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
    exact ENat.card_congr (Equiv.ofBijective φ hφ_bij).symm
  rw [hcard_eq, Set.Finite.coe_toFinset]

/-! ### 4. Inductive Step via Semialgebraic Ray Pullback -/

private noncomputable def posRayBij (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 + t else (1 - t)⁻¹

private lemma posRayBij_pos (t : ℝ) : 0 < posRayBij t := by
  dsimp only [posRayBij]; split_ifs with h <;> [linarith; exact inv_pos.mpr (by linarith)]

private lemma posRayBij_continuous : Continuous posRayBij := by
  refine continuous_if_le continuous_const continuous_id
    (continuous_const.add continuous_id).continuousOn
    ((continuous_const.sub continuous_id).continuousOn.inv₀ fun x hx ↦ ?_) ?_
  · change 1 - x ≠ 0; change x ≤ 0 at hx; linarith
  · intro x hx; change 0 = x at hx; simp [← hx]

private lemma posRayBij_strictMono : StrictMono posRayBij := by
  intro a b hab
  dsimp only [posRayBij]
  split_ifs with ha hb hb
  · linarith
  · linarith
  · have h1 : (1 - a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  · exact inv_strictAnti₀ (by linarith) (by linarith)

private lemma posRayBij_surj_Ioi {s : ℝ} (hs : 0 < s) : ∃ t : ℝ, posRayBij t = s := by
  by_cases h1 : 1 ≤ s
  · refine ⟨s - 1, ?_⟩
    rw [posRayBij, ite_eq_left (by linarith)]; ring
  · push Not at h1
    refine ⟨1 - s⁻¹, ?_⟩
    have hlt : 1 - s⁻¹ < 0 := by
      have : 1 < s⁻¹ := (one_lt_inv₀ hs).mpr h1
      linarith
    rw [posRayBij, ite_eq_right (not_le.mpr hlt)]
    simp [sub_sub_cancel, inv_inv]

private lemma posRayBij_eq_iff (t s : ℝ) :
    s = posRayBij t ↔ (0 ≤ t ∧ s = 1 + t) ∨ (t < 0 ∧ s * (1 - t) = 1) := by
  dsimp only [posRayBij]
  rcases le_or_gt 0 t with ht | ht
  · rw [ite_eq_left ht]; simp [ht, not_lt.mpr ht]
  · rw [ite_eq_right (not_le.mpr ht)]
    have hne : 1 - t ≠ 0 := by linarith
    simp only [ht, not_le.mpr ht, false_and, true_and, false_or]
    rw [← one_div, eq_div_iff hne]

private lemma encard_const_on_isPreconnected {f : ℝ → ℕ∞} {I : Set ℝ}
    (hI : IsPreconnected I)
    (hloc : ∀ x ∈ I, ∃ δ > (0 : ℝ), ∀ x', x - δ < x' → x' < x + δ → f x' = f x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) : f x₁ = f x₂ := by
  have hOpen : ∀ (P : ℕ∞ → Prop),
      IsOpen {x : ℝ | ∃ δ > (0 : ℝ), ∀ x', x - δ < x' → x' < x + δ → P (f x')} := fun P ↦
    isOpen_iff_mem_nhds.mpr fun x ⟨δ, hδ, h⟩ ↦
      Filter.mem_of_superset
        (Ioo_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ))
        fun y ⟨hy1, hy2⟩ ↦ ⟨min (y - (x - δ)) ((x + δ) - y),
          lt_min (by linarith) (by linarith),
          fun z hz1 hz2 ↦ h z (by linarith [min_le_left (y - (x - δ)) ((x + δ) - y)])
            (by linarith [min_le_right (y - (x - δ)) ((x + δ) - y)])⟩
  let U : Set ℝ := {x | ∃ δ > (0 : ℝ), ∀ x', x - δ < x' → x' < x + δ → f x' = f x₁}
  let V : Set ℝ := {x | ∃ δ > (0 : ℝ), ∀ x', x - δ < x' → x' < x + δ → f x' ≠ f x₁}
  have hcov : I ⊆ U ∪ V := fun x hx ↦ by
    obtain ⟨δ, hδ, h⟩ := hloc x hx
    by_cases heq : f x = f x₁
    · exact Or.inl ⟨δ, hδ, fun x' h1 h2 ↦ (h x' h1 h2).trans heq⟩
    · exact Or.inr ⟨δ, hδ, fun x' h1 h2 ↦ by rw [h x' h1 h2]; exact heq⟩
  have hdisj : I ∩ (U ∩ V) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x
    ⟨_, ⟨δ₁, hδ₁, h1⟩, ⟨δ₂, hδ₂, h2⟩⟩ ↦
      h2 x (by linarith) (by linarith) (h1 x (by linarith) (by linarith))
  by_contra hne
  have hx₂V : x₂ ∈ I ∩ V := ⟨hx₂, by
    obtain ⟨δ, hδ, h⟩ := hloc x₂ hx₂
    exact ⟨δ, hδ, fun x' h1 h2 ↦ by rw [h x' h1 h2]; exact Ne.symm hne⟩⟩
  have ⟨z, hzI, hzU, hzV⟩ :=
    hI U V (hOpen (· = f x₁)) (hOpen (· ≠ f x₁)) hcov ⟨x₁, hx₁, hloc x₁ hx₁⟩ ⟨x₂, hx₂V⟩
  exact Set.notMem_empty z (hdisj ▸ ⟨hzI, hzU, hzV⟩)

private lemma exists_bound_of_bad_encard_le {D : OMinimalStructure} {n : ℕ}
    (ih : ∀ {A : Set (Fin (n + 1) → ℝ)}, D.IsDefinable A →
      (∀ a : Fin n → ℝ, {y : ℝ | Fin.snoc a y ∈ A}.Finite) →
      ∃ N : ℕ, ∀ a : Fin n → ℝ, {y : ℝ | Fin.snoc a y ∈ A}.encard ≤ N) :
    ∀ (k : ℕ) {B : Set (Fin (n + 2) → ℝ)} {E : Set (Fin (n + 1) → ℝ)},
      D.IsDefinable B → D.IsDefinable E →
      (∀ w : Fin (n + 1) → ℝ, {y : ℝ | Fin.snoc w y ∈ B}.Finite) →
      (∀ a : Fin n → ℝ, {x : ℝ | Fin.snoc a x ∈ E}.encard ≤ k) →
      (∀ a : Fin n → ℝ, ∀ x : ℝ, Fin.snoc a x ∉ E →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x' : ℝ, x - δ < x' → x' < x + δ →
          {y : ℝ | Fin.snoc (Fin.snoc a x') y ∈ B}.encard =
            {y : ℝ | Fin.snoc (Fin.snoc a x) y ∈ B}.encard) →
      ∃ N : ℕ, ∀ w : Fin (n + 1) → ℝ, {y : ℝ | Fin.snoc w y ∈ B}.encard ≤ N
  | 0, B, E, hB, _, hfinB, hE0, hloc => by
    let S₀ : Set (Fin (n + 1) → ℝ) :=
      {u | Fin.snoc (Fin.snoc (Fin.init u) 0) (u (Fin.last n)) ∈ B}
    have hS₀ : D.IsDefinable S₀ := by
      have hswap : D.IsDefinable {z : Fin (n + 2) → ℝ |
          Fin.snoc (Fin.snoc (Fin.init (Fin.init z)) (z (Fin.last (n + 1))))
            (z (Fin.last n).castSucc) ∈ B} := by
        refine (hB.preimage_coord (Fin.lastCases (Fin.last n).castSucc
          (Fin.lastCases (Fin.last (n + 1)) fun i ↦ i.castSucc.castSucc))).of_eq
            (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ B) ?_)
        ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i <;> simp [Fin.init]
      refine (hswap.preimage_snoc_const 0).of_eq (Set.ext fun u ↦ ?_)
      simp only [S₀, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
    obtain ⟨N, hN⟩ := ih hS₀ (fun a ↦ by
      simpa [S₀, Fin.init_snoc, Fin.snoc_last] using hfinB (Fin.snoc a 0))
    refine ⟨N, fun w ↦ ?_⟩
    have hEa_empty : ∀ x : ℝ, Fin.snoc (Fin.init w) x ∉ E := fun x hx ↦ by
      have h0 : {t : ℝ | Fin.snoc (Fin.init w) t ∈ E} = ∅ :=
        Set.encard_eq_zero.mp (le_antisymm (by simpa using hE0 (Fin.init w)) bot_le)
      exact Set.notMem_empty x (h0 ▸ hx)
    have hconst := encard_const_on_isPreconnected isPreconnected_univ
      (fun x _ ↦ hloc (Fin.init w) x (hEa_empty x)) (mem_univ (w (Fin.last n))) (mem_univ 0)
    rw [← Fin.snoc_init_self w, hconst]
    simpa [S₀, Fin.init_snoc, Fin.snoc_last] using hN (Fin.init w)
  | k + 1, B, E, hB, hE, hfinB, hEk, hloc => by
    let IsMaxE : Set (Fin (n + 1) → ℝ) :=
      {u | u ∈ E ∧ ∀ t : ℝ, Fin.snoc (Fin.init u) t ∈ E → t ≤ u (Fin.last n)}
    have hE' : D.IsDefinable {z : Fin (n + 2) → ℝ |
        Fin.snoc (Fin.init (Fin.init z)) (z (Fin.last (n + 1))) ∈ E} := by
      refine (hE.preimage_coord (Fin.lastCases (Fin.last (n + 1))
        fun i ↦ i.castSucc.castSucc)).of_eq
          (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ E) ?_)
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
    have hIsMaxE : D.IsDefinable IsMaxE := by
      have hAll :=
        (hE'.imp (IsDefinable.le_coord D (Fin.last (n + 1)) (Fin.last n).castSucc)).forall_snoc
      refine (hE.inter hAll).of_eq (Set.ext fun u ↦ ?_)
      simp only [IsMaxE, mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc]
    have hMax_unique : ∀ a m₁ m₂,
        Fin.snoc a m₁ ∈ IsMaxE → Fin.snoc a m₂ ∈ IsMaxE → m₁ = m₂ :=
      fun a m₁ m₂ h₁ h₂ ↦ le_antisymm
        (by simpa [IsMaxE, Fin.init_snoc, Fin.snoc_last] using
          h₂.2 m₁ (by simpa [Fin.init_snoc] using h₁.1))
        (by simpa [IsMaxE, Fin.init_snoc, Fin.snoc_last] using
          h₁.2 m₂ (by simpa [Fin.init_snoc] using h₂.1))
    have hBproj : ∀ (m : ℕ) (p : Fin n → Fin m) (ix iy : Fin m),
        D.IsDefinable {u : Fin m → ℝ |
          Fin.snoc (Fin.snoc (fun i ↦ u (p i)) (u ix)) (u iy) ∈ B} :=
      fun m p ix iy ↦ by
        refine (hB.preimage_coord (Fin.lastCases iy (Fin.lastCases ix p))).of_eq
          (Set.ext fun u ↦ iff_of_eq <| congrArg (· ∈ B) ?_)
        ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i <;> simp
    -- 1. Empty `E_a` slice `S_empty`:
    let S_empty : Set (Fin (n + 1) → ℝ) :=
      {u | (∀ t : ℝ, Fin.snoc (Fin.init u) t ∉ E) ∧
        Fin.snoc (Fin.snoc (Fin.init u) 0) (u (Fin.last n)) ∈ B}
    have hS_empty : D.IsDefinable S_empty := by
      have hNoE : D.IsDefinable
          {u : Fin (n + 1) → ℝ | ∀ t : ℝ, Fin.snoc (Fin.init u) t ∉ E} := by
        refine hE'.compl.forall_snoc.of_eq (Set.ext fun u ↦ ?_)
        simp only [mem_ofPred_eq, mem_compl_iff, Fin.init_snoc, Fin.snoc_last]
      have hB0 : D.IsDefinable {u : Fin (n + 1) → ℝ |
          Fin.snoc (Fin.snoc (Fin.init u) 0) (u (Fin.last n)) ∈ B} := by
        refine ((hBproj (n + 2) (fun i ↦ i.castSucc.castSucc) (Fin.last (n + 1))
          (Fin.last n).castSucc).preimage_snoc_const 0).of_eq (Set.ext fun u ↦ ?_)
        simp only [mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]; rfl
      exact (hNoE.inter hB0).of_eq (by ext u; rfl)
    obtain ⟨N₀, hN₀⟩ := ih hS_empty (fun a ↦ (hfinB (Fin.snoc a 0)).subset fun y hy ↦ by
      simpa [S_empty, Fin.init_snoc, Fin.snoc_last] using hy.2)
    -- 2. Maximum-point slice `S_max`:
    let S_max : Set (Fin (n + 1) → ℝ) :=
      {u | ∃ m : ℝ, Fin.snoc (Fin.init u) m ∈ IsMaxE ∧
        Fin.snoc (Fin.snoc (Fin.init u) m) (u (Fin.last n)) ∈ B}
    have hS_max : D.IsDefinable S_max := by
      have hM : D.IsDefinable {z : Fin (n + 2) → ℝ |
          Fin.snoc (Fin.init (Fin.init z)) (z (Fin.last (n + 1))) ∈ IsMaxE} := by
        refine (hIsMaxE.preimage_coord (Fin.lastCases (Fin.last (n + 1))
          fun i ↦ i.castSucc.castSucc)).of_eq
            (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ IsMaxE) ?_)
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init]
      refine (hM.inter (hBproj (n + 2) (fun i ↦ i.castSucc.castSucc) (Fin.last (n + 1))
        (Fin.last n).castSucc)).exists_snoc.of_eq (Set.ext fun u ↦ ?_)
      simp only [S_max, mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last,
        Fin.snoc_castSucc]; rfl
    obtain ⟨N_max, hN_max⟩ := ih hS_max (fun a ↦ by
      by_cases hex : ∃ m : ℝ, Fin.snoc a m ∈ IsMaxE
      · obtain ⟨m, hm⟩ := hex
        refine (hfinB (Fin.snoc a m)).subset fun y hy ↦ ?_
        simp only [S_max, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at hy
        obtain ⟨m', hm', hB'⟩ := hy
        rw [hMax_unique a m' m hm' hm] at hB'; exact hB'
      · exact Set.finite_empty.subset fun y hy ↦ by
          simp only [S_max, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at hy
          obtain ⟨m, hm, _⟩ := hy; exact hex ⟨m, hm⟩)
    -- 3. Above-maximum ray slice `S_above` (sampled at `m + 1`):
    let S_above : Set (Fin (n + 1) → ℝ) :=
      {u | ∃ m : ℝ, Fin.snoc (Fin.init u) m ∈ IsMaxE ∧
        Fin.snoc (Fin.snoc (Fin.init u) (m + 1)) (u (Fin.last n)) ∈ B}
    have hS_above : D.IsDefinable S_above := by
      have hM : D.IsDefinable {z : Fin (n + 3) → ℝ |
          Fin.snoc (fun i : Fin n ↦ z i.castSucc.castSucc.castSucc)
            (z (Fin.last (n + 1)).castSucc) ∈ IsMaxE} := by
        refine (hIsMaxE.preimage_coord (Fin.lastCases (Fin.last (n + 1)).castSucc
          fun i ↦ i.castSucc.castSucc.castSucc)).of_eq
            (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ IsMaxE) ?_)
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      have hEq : D.IsDefinable {z : Fin (n + 3) → ℝ |
          z (Fin.last (n + 2)) = z (Fin.last (n + 1)).castSucc + 1} :=
        (IsDefinable.poly_zero D (X (Fin.last (n + 2)) - (X (Fin.last (n + 1)).castSucc + 1))).of_eq
          (by ext z; simp [sub_eq_zero])
      have hinner := (hM.inter (hEq.inter (hBproj (n + 3) (fun i ↦ i.castSucc.castSucc.castSucc)
        (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc))).exists_snoc.exists_snoc
      refine hinner.of_eq (Set.ext fun u ↦ ?_)
      simp only [S_above, mem_ofPred_eq, mem_inter_iff, Fin.snoc_last, Fin.snoc_castSucc]
      exact ⟨fun ⟨m, s, hm, hs, hBs⟩ ↦ ⟨m, hm, hs ▸ hBs⟩,
        fun ⟨m, hm, hBm⟩ ↦ ⟨m, m + 1, hm, rfl, hBm⟩⟩
    obtain ⟨N_above, hN_above⟩ := ih hS_above (fun a ↦ by
      by_cases hex : ∃ m : ℝ, Fin.snoc a m ∈ IsMaxE
      · obtain ⟨m, hm⟩ := hex
        refine (hfinB (Fin.snoc a (m + 1))).subset fun y hy ↦ ?_
        simp only [S_above, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at hy
        obtain ⟨m', hm', hB'⟩ := hy
        rw [hMax_unique a m' m hm' hm] at hB'; exact hB'
      · exact Set.finite_empty.subset fun y hy ↦ by
          simp only [S_above, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at hy
          obtain ⟨m, hm, _⟩ := hy; exact hex ⟨m, hm⟩)
    -- 4. Pullback of `(-∞, m(a))` along `t ↦ m - posRayBij (-t)`:
    let B_pull : Set (Fin (n + 2) → ℝ) :=
      {u | ∃ m : ℝ, Fin.snoc (Fin.init (Fin.init u)) m ∈ IsMaxE ∧
        Fin.snoc (Fin.snoc (Fin.init (Fin.init u))
          (m - posRayBij (-(u (Fin.last n).castSucc)))) (u (Fin.last (n + 1))) ∈ B}
    let E_pull : Set (Fin (n + 1) → ℝ) :=
      {u | ∃ m : ℝ, Fin.snoc (Fin.init u) m ∈ IsMaxE ∧
        Fin.snoc (Fin.init u) (m - posRayBij (-(u (Fin.last n)))) ∈ E}
    have hPhiRel : ∀ (m : ℕ) (it is_ : Fin m),
        D.IsDefinable {z : Fin m → ℝ | z is_ = posRayBij (-z it)} := fun m it is_ ↦ by
      have h1 : D.IsDefinable {z : Fin m → ℝ | z is_ = 1 - z it} :=
        (IsDefinable.poly_zero D (X is_ - (1 - X it))).of_eq (by ext z; simp [sub_eq_zero])
      have h2 : D.IsDefinable {z : Fin m → ℝ | z is_ * (1 + z it) = 1} :=
        (IsDefinable.poly_zero D (X is_ * (1 + X it) - 1)).of_eq (by ext z; simp [sub_eq_zero])
      refine (((IsDefinable.coord_le_const D it 0).inter h1).union
        ((IsDefinable.const_lt_coord D 0 it).inter h2)).of_eq (Set.ext fun z ↦ ?_)
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, posRayBij_eq_iff, Left.nonneg_neg_iff,
        neg_lt_zero, sub_neg_eq_add, ← sub_eq_add_neg]
    have hB_pull : D.IsDefinable B_pull := by
      have hM : D.IsDefinable {z : Fin (n + 5) → ℝ |
          Fin.snoc (fun i : Fin n ↦ z i.castSucc.castSucc.castSucc.castSucc.castSucc)
            (z (Fin.last (n + 2)).castSucc.castSucc) ∈ IsMaxE} := by
        refine (hIsMaxE.preimage_coord (Fin.lastCases (Fin.last (n + 2)).castSucc.castSucc
          fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)).of_eq
            (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ IsMaxE) ?_)
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      have hXeq : D.IsDefinable {z : Fin (n + 5) → ℝ |
          z (Fin.last (n + 4)) =
            z (Fin.last (n + 2)).castSucc.castSucc - z (Fin.last (n + 3)).castSucc} :=
        (IsDefinable.poly_zero D (X (Fin.last (n + 4)) -
          (X (Fin.last (n + 2)).castSucc.castSucc - X (Fin.last (n + 3)).castSucc))).of_eq
          (by ext z; simp [sub_eq_zero])
      have hB5 := hBproj (n + 5) (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n + 4)) (Fin.last (n + 1)).castSucc.castSucc.castSucc
      have hPhi5 := hPhiRel (n + 5) (Fin.last n).castSucc.castSucc.castSucc.castSucc
        (Fin.last (n + 3)).castSucc
      have hcomb := (hM.inter (hPhi5.inter (hXeq.inter hB5))).exists_snoc.exists_snoc.exists_snoc
      refine hcomb.of_eq (Set.ext fun u ↦ ?_)
      simp only [B_pull, mem_ofPred_eq, mem_inter_iff, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨m, s, x, hm, hs, hx, hBx⟩
        refine ⟨m, hm, ?_⟩; rwa [hx, hs] at hBx
      · rintro ⟨m, hm, hBm⟩
        exact ⟨m, posRayBij (-(u (Fin.last n).castSucc)),
          m - posRayBij (-(u (Fin.last n).castSucc)), hm, rfl, rfl, hBm⟩
    have hE_pull : D.IsDefinable E_pull := by
      have hM : D.IsDefinable {z : Fin (n + 4) → ℝ |
          Fin.snoc (fun i : Fin n ↦ z i.castSucc.castSucc.castSucc.castSucc)
            (z (Fin.last (n + 1)).castSucc.castSucc) ∈ IsMaxE} := by
        refine (hIsMaxE.preimage_coord (Fin.lastCases (Fin.last (n + 1)).castSucc.castSucc
          fun i ↦ i.castSucc.castSucc.castSucc.castSucc)).of_eq
            (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ IsMaxE) ?_)
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      have hXeq : D.IsDefinable {z : Fin (n + 4) → ℝ |
          z (Fin.last (n + 3)) =
            z (Fin.last (n + 1)).castSucc.castSucc - z (Fin.last (n + 2)).castSucc} :=
        (IsDefinable.poly_zero D (X (Fin.last (n + 3)) -
          (X (Fin.last (n + 1)).castSucc.castSucc - X (Fin.last (n + 2)).castSucc))).of_eq
          (by ext z; simp [sub_eq_zero])
      have hEx : D.IsDefinable {z : Fin (n + 4) → ℝ |
          Fin.snoc (fun i : Fin n ↦ z i.castSucc.castSucc.castSucc.castSucc)
            (z (Fin.last (n + 3))) ∈ E} := by
        refine (hE.preimage_coord (Fin.lastCases (Fin.last (n + 3))
          fun i ↦ i.castSucc.castSucc.castSucc.castSucc)).of_eq
            (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ E) ?_)
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      have hPhi4 := hPhiRel (n + 4) (Fin.last n).castSucc.castSucc.castSucc
        (Fin.last (n + 2)).castSucc
      have hcomb := (hM.inter (hPhi4.inter (hXeq.inter hEx))).exists_snoc.exists_snoc.exists_snoc
      refine hcomb.of_eq (Set.ext fun u ↦ ?_)
      simp only [E_pull, mem_ofPred_eq, mem_inter_iff, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨m, s, x, hm, hs, hx, hEx'⟩
        refine ⟨m, hm, ?_⟩; rwa [hx, hs] at hEx'
      · rintro ⟨m, hm, hEm⟩
        exact ⟨m, posRayBij (-(u (Fin.last n))),
          m - posRayBij (-(u (Fin.last n))), hm, rfl, rfl, hEm⟩
    have hfinB_pull : ∀ w : Fin (n + 1) → ℝ, {y : ℝ | Fin.snoc w y ∈ B_pull}.Finite :=
      fun w ↦ by
      by_cases hex : ∃ m : ℝ, Fin.snoc (Fin.init w) m ∈ IsMaxE
      · obtain ⟨m, hm⟩ := hex
        let xw : ℝ := m - posRayBij (-(w (Fin.last n)))
        refine (hfinB (Fin.snoc (Fin.init w) xw)).subset fun y hy ↦ ?_
        simp only [B_pull, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] at hy
        obtain ⟨m', hm', hB'⟩ := hy
        have hmeq : m' = m := hMax_unique (Fin.init w) m' m hm' hm
        simpa only [mem_ofPred_eq, xw, hmeq] using hB'
      · exact Set.finite_empty.subset fun y hy ↦ by
          simp only [B_pull, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] at hy
          obtain ⟨m, hm, _⟩ := hy; exact hex ⟨m, hm⟩
    have hE_pull_card : ∀ a : Fin n → ℝ, {t : ℝ | Fin.snoc a t ∈ E_pull}.encard ≤ k :=
      fun a ↦ by
      by_cases hex : ∃ m : ℝ, Fin.snoc a m ∈ IsMaxE
      · obtain ⟨m, hm⟩ := hex
        let ψ : ℝ → ℝ := fun t ↦ m - posRayBij (-t)
        have hψ_inj : Function.Injective ψ := fun t₁ t₂ h ↦ by
          have : posRayBij (-t₁) = posRayBij (-t₂) := by linarith
          linarith [posRayBij_strictMono.injective this]
        have himg : ψ '' {t : ℝ | Fin.snoc a t ∈ E_pull} ⊆
            {x : ℝ | Fin.snoc a x ∈ E} \ {m} := by
          rintro _ ⟨t, ht, rfl⟩
          simp only [E_pull, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at ht
          obtain ⟨m', hm', hEt⟩ := ht
          rw [hMax_unique a m' m hm' hm] at hEt
          refine ⟨hEt, fun heq ↦ ?_⟩
          have heq' : m - posRayBij (-t) = m := Set.mem_singleton_iff.mp heq
          linarith [posRayBij_pos (-t)]
        have hle1 : ({t : ℝ | Fin.snoc a t ∈ E_pull}).encard ≤
            ({x : ℝ | Fin.snoc a x ∈ E} \ {m}).encard := by
          rw [← hψ_inj.encard_image]
          exact Set.encard_le_encard himg
        have hadd : ({x : ℝ | Fin.snoc a x ∈ E} \ {m}).encard + 1 =
            ({x : ℝ | Fin.snoc a x ∈ E}).encard :=
          Set.encard_sdiff_singleton_add_one (by simpa [IsMaxE] using hm.1)
        have hle2 : ({x : ℝ | Fin.snoc a x ∈ E} \ {m}).encard + 1 ≤ (k : ℕ∞) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using hadd.trans_le (hEk a)
        exact hle1.trans ((ENat.add_le_add_iff_right (ENat.natCast_ne_top 1)).mp hle2)
      · have hempty : {t : ℝ | Fin.snoc a t ∈ E_pull} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun t ⟨m, hm, _⟩ ↦
            hex ⟨m, by simpa [Fin.init_snoc] using hm⟩
        simp [hempty]
    have hloc_pull : ∀ a : Fin n → ℝ, ∀ t : ℝ, Fin.snoc a t ∉ E_pull →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t' : ℝ, t - δ < t' → t' < t + δ →
          {y : ℝ | Fin.snoc (Fin.snoc a t') y ∈ B_pull}.encard =
            {y : ℝ | Fin.snoc (Fin.snoc a t) y ∈ B_pull}.encard := by
      intro a t htNot
      by_cases hex : ∃ m : ℝ, Fin.snoc a m ∈ IsMaxE
      · obtain ⟨m, hm⟩ := hex
        let ψ : ℝ → ℝ := fun s ↦ m - posRayBij (-s)
        have hψ_cont : Continuous ψ :=
          continuous_const.sub (posRayBij_continuous.comp continuous_neg)
        have hnotE : Fin.snoc a (ψ t) ∉ E := fun hEψ ↦ htNot ⟨m,
          by simpa [Fin.init_snoc] using hm,
          by simpa [Fin.init_snoc, Fin.snoc_last] using hEψ⟩
        obtain ⟨δ₀, hδ₀, hloc₀⟩ := hloc a (ψ t) hnotE
        have hnhds : ∀ᶠ t' in nhds t, ψ t - δ₀ < ψ t' ∧ ψ t' < ψ t + δ₀ :=
          hψ_cont.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
        refine ⟨δ, hδ, fun t' ht1 ht2 ↦ ?_⟩
        have hψ' := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        have hfib : ∀ s : ℝ, {y : ℝ | Fin.snoc (Fin.snoc a s) y ∈ B_pull} =
            {y : ℝ | Fin.snoc (Fin.snoc a (ψ s)) y ∈ B} := fun s ↦ by
          ext y; simp only [B_pull, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
          refine ⟨fun ⟨m', hm', hB'⟩ ↦ ?_, fun hBy ↦ ⟨m, hm, hBy⟩⟩
          have hmeq : m' = m := hMax_unique a m' m hm' hm
          simpa only [ψ, hmeq] using hB'
        rw [hfib t', hfib t]
        exact hloc₀ (ψ t') hψ'.1 hψ'.2
      · refine ⟨1, one_pos, fun t' _ _ ↦ ?_⟩
        have h0 : ∀ s : ℝ, {y : ℝ | Fin.snoc (Fin.snoc a s) y ∈ B_pull} = ∅ := fun s ↦
          Set.eq_empty_iff_forall_notMem.mpr fun y ⟨m, hm, _⟩ ↦
            hex ⟨m, by simpa [Fin.init_snoc] using hm⟩
        rw [h0 t', h0 t]
    obtain ⟨N_pull, hN_pull⟩ :=
      exists_bound_of_bad_encard_le ih k hB_pull hE_pull hfinB_pull hE_pull_card hloc_pull
    -- 5. Combine all four regimes!
    refine ⟨max (max N₀ N_max) (max N_above N_pull), fun w ↦ ?_⟩
    let a : Fin n → ℝ := Fin.init w
    let x : ℝ := w (Fin.last n)
    have hw : w = Fin.snoc a x := (Fin.snoc_init_self w).symm
    rw [hw]
    have hEa_fin : ({t : ℝ | Fin.snoc a t ∈ E}).Finite :=
      Set.finite_of_encard_le_coe (hEk a)
    by_cases hne : ({t : ℝ | Fin.snoc a t ∈ E}).Nonempty
    · let m : ℝ :=
        hEa_fin.toFinset.max' (let ⟨t, ht⟩ := hne; ⟨t, hEa_fin.mem_toFinset.mpr ht⟩)
      have hm_max : Fin.snoc a m ∈ IsMaxE := by
        refine ⟨hEa_fin.mem_toFinset.mp (Finset.max'_mem _ _), fun t ht ↦ ?_⟩
        simp only [Fin.init_snoc, Fin.snoc_last] at ht ⊢
        exact Finset.le_max' _ _ (hEa_fin.mem_toFinset.mpr ht)
      rcases lt_trichotomy x m with hlt | hxm | hgt
      · obtain ⟨t, ht⟩ := posRayBij_surj_Ioi (sub_pos.mpr hlt)
        have hfib : {y : ℝ | Fin.snoc (Fin.snoc a x) y ∈ B} =
            {y : ℝ | Fin.snoc (Fin.snoc a (-t)) y ∈ B_pull} := by
          ext y; simp only [B_pull, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc,
            neg_neg, ht]
          refine ⟨fun hBy ↦ ⟨m, hm_max, by simpa only [sub_sub_cancel] using hBy⟩,
            fun ⟨m', hm', hB'⟩ ↦ ?_⟩
          rw [hMax_unique a m' m hm' hm_max, sub_sub_cancel] at hB'; exact hB'
        rw [hfib]
        exact (hN_pull (Fin.snoc a (-t))).trans
          (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
      · rw [hxm]
        have hfib : {y : ℝ | Fin.snoc (Fin.snoc a m) y ∈ B} ⊆
            {y : ℝ | Fin.snoc a y ∈ S_max} := fun y hy ↦ by
          simp only [S_max, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨m, hm_max, hy⟩
        exact (Set.encard_le_encard hfib).trans
          ((hN_max a).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _))))
      · have hconst := encard_const_on_isPreconnected (isPreconnected_Ioi (a := m))
          (fun t ht ↦ hloc a t fun hEt ↦ not_le_of_gt ht (by
            simpa [IsMaxE, Fin.init_snoc, Fin.snoc_last] using
              hm_max.2 t (by simpa [Fin.init_snoc] using hEt)))
          hgt (by linarith : m < m + 1)
        rw [hconst]
        have hfib : {y : ℝ | Fin.snoc (Fin.snoc a (m + 1)) y ∈ B} ⊆
            {y : ℝ | Fin.snoc a y ∈ S_above} := fun y hy ↦ by
          simp only [S_above, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
          exact ⟨m, hm_max, hy⟩
        exact (Set.encard_le_encard hfib).trans
          ((hN_above a).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))))
    · have hNoE : ∀ t : ℝ, Fin.snoc a t ∉ E := fun t ht ↦ hne ⟨t, ht⟩
      have hconst := encard_const_on_isPreconnected isPreconnected_univ
        (fun t _ ↦ hloc a t (hNoE t)) (mem_univ x) (mem_univ 0)
      rw [hconst]
      have hfib : {y : ℝ | Fin.snoc (Fin.snoc a 0) y ∈ B} ⊆
          {y : ℝ | Fin.snoc a y ∈ S_empty} := fun y hy ↦ by
        simp only [S_empty, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
        exact ⟨hNoE, hy⟩
      exact (Set.encard_le_encard hfib).trans
        ((hN₀ a).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _))))

/-! ### 5. Uniform Finiteness for Geometric O-Minimal Structures -/

/-- **Uniform Finiteness** for any geometric o-minimal structure `D` on `ℝ`: every definable
family whose vertical fibers are all finite admits a uniform finite cardinality bound. -/
theorem exists_encard_le_of_forall_finite (D : OMinimalStructure) :
    ∀ {n : ℕ} {B : Set (Fin (n + 1) → ℝ)}, D.IsDefinable B →
      (∀ a : Fin n → ℝ, {y : ℝ | Fin.snoc a y ∈ B}.Finite) →
      ∃ N : ℕ, ∀ a : Fin n → ℝ, {y : ℝ | Fin.snoc a y ∈ B}.encard ≤ N
  | 0, B, _, hfin => by
    have h0 := hfin Fin.elim0
    refine ⟨h0.toFinset.card, fun a ↦ ?_⟩
    rw [Subsingleton.elim a Fin.elim0, h0.encard_eq_coe_toFinset_card]
  | n + 1, B, hB, hfin => by
    have ih : ∀ {A : Set (Fin (n + 1) → ℝ)}, D.IsDefinable A →
        (∀ a : Fin n → ℝ, {y : ℝ | Fin.snoc a y ∈ A}.Finite) →
        ∃ N : ℕ, ∀ a : Fin n → ℝ, {y : ℝ | Fin.snoc a y ∈ A}.encard ≤ N :=
      fun hA hAfin ↦ exists_encard_le_of_forall_finite D hA hAfin
    let B' : Set (Fin (n + 2) → ℝ) := compactifyLast B
    have hB' : D.IsDefinable B' := isDefinable_compactifyLast hB
    have hcard_eq : ∀ w : Fin (n + 1) → ℝ,
        {z : ℝ | Fin.snoc w z ∈ B'}.encard = {y : ℝ | Fin.snoc w y ∈ B}.encard := fun w ↦
      (compactifyLast_fiber_eq B w).symm ▸ compactifyFiber_injective.encard_image _
    have hfinB' : ∀ w : Fin (n + 1) → ℝ, {z : ℝ | Fin.snoc w z ∈ B'}.Finite := fun w ↦
      (compactifyLast_fiber_eq B w).symm ▸ (hfin w).image compactifyFiber
    let Bad : Set (Fin (n + 1) → ℝ) := {w | ¬ GoodPoint B' w}
    have hBad : D.IsDefinable Bad := (isDefinable_goodPoint hB').compl
    have hBad_fin : ∀ a : Fin n → ℝ, {x : ℝ | Fin.snoc a x ∈ Bad}.Finite := fun a ↦ by
      let C : Set (Fin 2 → ℝ) := {u | Fin.snoc (Fin.snoc a (u 0)) (u 1) ∈ B'}
      have hC : D.IsDefinable C := hB'.fix_prefix a
      have hCfin : ∀ x : ℝ, {y : ℝ | ![x, y] ∈ C}.Finite := fun x ↦ by
        simpa [C] using hfinB' (Fin.snoc a x)
      convert finite_not_goodPoint_zero D hC hCfin using 1
      ext x; simp [Bad, C, goodPoint_snoc_iff]
    obtain ⟨K, hK⟩ := ih hBad hBad_fin
    have hloc : ∀ a : Fin n → ℝ, ∀ x : ℝ, Fin.snoc a x ∉ Bad →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x' : ℝ, x - δ < x' → x' < x + δ →
          {y : ℝ | Fin.snoc (Fin.snoc a x') y ∈ B'}.encard =
            {y : ℝ | Fin.snoc (Fin.snoc a x) y ∈ B'}.encard := fun a x hxGood ↦ by
      let C : Set (Fin 2 → ℝ) := {u | Fin.snoc (Fin.snoc a (u 0)) (u 1) ∈ B'}
      have hCbound : ∀ u v : ℝ, ![u, v] ∈ C → v ∈ Set.Ioo (-1 : ℝ) 1 := by
        rintro u v ⟨y, _, hv⟩
        have hv' : v = compactifyFiber y := by simpa using hv
        rw [hv']; exact compactifyFiber_mem_Ioo y
      have hCfin : ∀ u : ℝ, {v : ℝ | ![u, v] ∈ C}.Finite := fun u ↦ by
        simpa [C] using hfinB' (Fin.snoc a u)
      have hG0 : GoodPoint (n := 0) C ![x] :=
        (goodPoint_snoc_iff B' a x).mp (not_not.mp hxGood)
      simpa [C] using locally_constant_encard_at_goodPoint hCbound hCfin hG0
    obtain ⟨N, hN⟩ := exists_bound_of_bad_encard_le ih K hB' hBad hfinB' hK hloc
    exact ⟨N, fun w ↦ by rw [← hcard_eq w]; exact hN w⟩

end Real.OMinimalStructure

/-! ### 6. Frontier Cardinality to Interval Complexity and Strong O-Minimality -/

namespace Real

open FirstOrder FirstOrder.Language Set

private lemma subset_or_disjoint_of_disjoint_frontier_real {A I : Set ℝ}
    (hI : IsPreconnected I) (hdisj : Disjoint I (frontier A)) : I ⊆ A ∨ Disjoint I A := by
  have hcov : I ⊆ interior A ∪ interior Aᶜ := fun x hx ↦ by
    have hnf : x ∉ frontier A := disjoint_left.mp hdisj hx
    by_cases hxA : x ∈ A
    · exact Or.inl (by_contra fun hni ↦ hnf ⟨subset_closure hxA, hni⟩)
    · refine Or.inr ?_
      rw [interior_compl]
      exact fun hcl ↦ hnf ⟨hcl, fun hi ↦ hxA (interior_subset hi)⟩
  rcases hI.subset_or_subset isOpen_interior isOpen_interior
      (disjoint_left.mpr fun x h1 h2 ↦
        (interior_subset h2 : x ∈ Aᶜ) (interior_subset h1)) hcov with h1 | h2
  · exact Or.inl (h1.trans interior_subset)
  · exact Or.inr (disjoint_left.mpr fun x hxI hxA ↦ (interior_subset (h2 hxI)) hxA)

/-- A subset of `ℝ` whose topological frontier has cardinality at most `N` has interval complexity
at most `N + 1`. -/
theorem hasIntervalComplexityLe_of_frontier_encard_le {A : Set ℝ} {N : ℕ}
    (hfr : (frontier A).encard ≤ N) : A.HasIntervalComplexityLe (N + 1) := by
  classical
  have hfin : (frontier A).Finite := Set.finite_of_encard_le_coe hfr
  let F : Finset ℝ := hfin.toFinset
  let m : ℕ := F.card
  have hm_le : m ≤ N := by
    have hcoe : (m : ℕ∞) ≤ (N : ℕ∞) := by
      simpa [m, F, hfin.encard_eq_coe_toFinset_card] using hfr
    exact Nat.cast_le.mp hcoe
  cases hm : m with
  | zero =>
    have hFempty : frontier A = ∅ := by
      have : hfin.toFinset = ∅ := Finset.card_eq_zero.mp hm
      rw [← hfin.coe_toFinset, this, Finset.coe_empty]
    rcases subset_or_disjoint_of_disjoint_frontier_real isPreconnected_univ
        (by rw [hFempty]; exact disjoint_empty _) with h1 | h2
    · refine ⟨∅, {Set.univ}, by simp, by simp, fun I hI ↦ ?_, by
        ext x; simp [h1 (mem_univ x)]⟩
      rcases Set.mem_singleton_iff.mp hI with rfl; exact .univ
    · refine ⟨∅, ∅, by simp, by simp, by simp, by
        ext x; simp [disjoint_left.mp h2 (mem_univ x)]⟩
  | succ m' =>
    let p : Fin (m' + 1) ↪o ℝ := F.orderEmbOfFin hm
    have hF_eq : frontier A = Set.range p := by
      rw [← hfin.coe_toFinset]; exact (Finset.range_orderEmbOfFin F hm).symm
    let ivl : Fin (m' + 2) → Set ℝ := fun j ↦
      if h0 : j.val = 0 then Set.Iio (p 0)
      else if hlast : j.val = m' + 1 then Set.Ioi (p (Fin.last m'))
      else Set.Ioo (p ⟨j.val - 1, by omega⟩) (p ⟨j.val, by omega⟩)
    have hivl_open : ∀ j, (ivl j).IsOpenIntervalOrRay := fun j ↦ by
      dsimp only [ivl]; split_ifs
      · exact .Iio _
      · exact .Ioi _
      · exact .Ioo _ _
    have hivl_preconn : ∀ j, IsPreconnected (ivl j) := fun j ↦ by
      dsimp only [ivl]; split_ifs
      · exact isPreconnected_Iio
      · exact isPreconnected_Ioi
      · exact isPreconnected_Ioo
    have hivl_disj : ∀ j, Disjoint (ivl j) (frontier A) := fun j ↦ by
      rw [hF_eq, Set.disjoint_left]
      rintro x hx ⟨i, rfl⟩
      dsimp only [ivl] at hx
      split_ifs at hx with h0 hlast
      · exact not_lt_of_ge (p.monotone (Fin.zero_le i)) hx
      · exact not_lt_of_ge (p.monotone (Fin.le_last i)) hx
      · have h1 : (⟨j.val - 1, by omega⟩ : Fin (m' + 1)) < i := p.lt_iff_lt.mp hx.1
        have h2 : i < (⟨j.val, by omega⟩ : Fin (m' + 1)) := p.lt_iff_lt.mp hx.2
        have h1' : j.val - 1 < i.val := h1
        have h2' : i.val < j.val := h2
        omega
    have hivl_cover : ∀ x : ℝ, x ∉ frontier A → ∃ j : Fin (m' + 2), x ∈ ivl j := by
      intro x hx
      rw [hF_eq] at hx
      by_cases hlow : x < p 0
      · exact ⟨0, by simp [ivl, hlow]⟩
      · by_cases hhigh : p (Fin.last m') < x
        · exact ⟨Fin.last (m' + 1), by simp [ivl, hhigh]⟩
        · push Not at hlow hhigh
          have hne_i : ∀ i : Fin (m' + 1), p i ≠ x := fun i h ↦ hx ⟨i, h⟩
          have hS_ne : (Finset.univ.filter fun i : Fin (m' + 1) ↦ p i < x).Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hlow (hne_i 0)⟩⟩
          let i₀ : Fin (m' + 1) := (Finset.univ.filter fun i ↦ p i < x).max' hS_ne
          have hi₀_lt : p i₀ < x := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
          have hi₀_ne_last : i₀.val < m' := by
            by_contra hge
            have hlt : i₀.val < m' + 1 := i₀.isLt
            have : i₀ = Fin.last m' := by ext; dsimp; omega
            rw [this] at hi₀_lt; linarith
          let j : Fin (m' + 2) := ⟨i₀.val + 1, by omega⟩
          refine ⟨j, ?_⟩
          have hj0 : j.val ≠ 0 := by dsimp only [j]; omega
          have hjlast : j.val ≠ m' + 1 := by dsimp only [j]; omega
          dsimp only [ivl]; rw [dite_eq_right hj0, dite_eq_right hjlast]
          refine ⟨by convert hi₀_lt using 2; ext; simp [j], ?_⟩
          let i₁ : Fin (m' + 1) := ⟨i₀.val + 1, by omega⟩
          have hnot : ¬ p i₁ < x := fun hlt ↦ by
            have hle : i₁ ≤ i₀ :=
              Finset.le_max' (Finset.univ.filter fun i : Fin (m' + 1) ↦ p i < x) i₁
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            have : i₁.val ≤ i₀.val := hle
            dsimp only [i₁] at this; omega
          exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hne_i i₁))
    let P : Set ℝ := A ∩ frontier A
    let ℐ : Set (Set ℝ) := {I | ∃ j : Fin (m' + 2), I = ivl j ∧ ivl j ⊆ A}
    refine ⟨P, ℐ, ?_, ?_, ?_, ?_⟩
    · exact (Set.encard_le_encard inter_subset_right).trans
        (hfr.trans (Nat.cast_le.mpr (Nat.le_succ N)))
    · have hsub : ℐ ⊆ Set.range ivl := fun I ⟨j, hj, _⟩ ↦ ⟨j, hj.symm⟩
      refine (Set.encard_le_encard hsub).trans ?_
      rw [← Set.image_univ]
      refine (Set.encard_image_le ivl Set.univ).trans ?_
      simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact Nat.cast_le.mpr (by omega)
    · rintro I ⟨j, rfl, _⟩; exact hivl_open j
    · ext x
      simp only [mem_union, mem_sUnion, P, ℐ, mem_inter_iff]
      constructor
      · intro hxA
        by_cases hxf : x ∈ frontier A
        · exact Or.inl ⟨hxA, hxf⟩
        · obtain ⟨j, hxj⟩ := hivl_cover x hxf
          rcases subset_or_disjoint_of_disjoint_frontier_real (hivl_preconn j) (hivl_disj j) with
            hsub | hdisj
          · exact Or.inr ⟨ivl j, ⟨j, rfl, hsub⟩, hxj⟩
          · exact False.elim (disjoint_left.mp hdisj hxj hxA)
      · rintro (⟨hxA, _⟩ | ⟨I, ⟨j, rfl, hsub⟩, hxj⟩)
        · exact hxA
        · exact hsub hxj

/-- **Strong O-Minimality for Real Expansions**: every first-order o-minimal expansion
`realExpansion F` on `ℝ` is strongly o-minimal (every model of its theory is o-minimal). -/
theorem isStronglyOMinimal_realExpansion_of_isOMinimal {F : FunctionFamily}
    (hOmin : (realExpansion F).IsOMinimal ℝ) :
    (realExpansion F).IsStronglyOMinimal ℝ := by
  let D : OMinimalStructure := toOMinimalStructureOfRealExpansion hOmin
  rw [isStronglyOMinimal_iff_forall_hasUniformIntervalComplexityIn]
  intro n φ
  let S : Set (Fin (n + 1) → ℝ) := {w | φ.Realize (Sum.elim (Fin.init w) ![w (Fin.last n)])}
  have hS : D.IsDefinable S := by
    rw [toOMinimalStructureOfRealExpansion_isDefinable_iff]
    let g : Fin n ⊕ Fin 1 → Fin (n + 1) := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
    have hdef : (∅ : Set ℝ).Definable (realExpansion F) S := by
      refine Set.empty_definable_iff.mpr ⟨φ.relabel g, Set.ext fun w ↦ ?_⟩
      simp only [S, mem_ofPred_eq, Formula.realize_relabel]
      exact iff_of_eq (congrArg φ.Realize (funext fun p ↦ match p with
        | Sum.inl i => rfl
        | Sum.inr j => by rw [Subsingleton.elim j 0]; rfl))
    exact hdef.mono (empty_subset _)
  let Fr : Set (Fin (n + 1) → ℝ) :=
    {w | ∀ ε : ℝ, 0 < ε →
      (∃ y₁ : ℝ, w (Fin.last n) - ε < y₁ ∧ y₁ < w (Fin.last n) + ε ∧
        Fin.snoc (Fin.init w) y₁ ∈ S) ∧
      (∃ y₂ : ℝ, w (Fin.last n) - ε < y₂ ∧ y₂ < w (Fin.last n) + ε ∧
        Fin.snoc (Fin.init w) y₂ ∉ S)}
  have hFr : D.IsDefinable Fr := by
    have hS' : D.IsDefinable {z : Fin (n + 3) → ℝ |
        Fin.snoc (fun i : Fin n ↦ z i.castSucc.castSucc.castSucc)
          (z (Fin.last (n + 2))) ∈ S} := by
      refine (hS.preimage_coord (Fin.lastCases (Fin.last (n + 2))
        fun i ↦ i.castSucc.castSucc.castSucc)).of_eq
          (Set.ext fun z ↦ iff_of_eq <| congrArg (· ∈ S) ?_)
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    have hIvl := (OMinimalStructure.IsDefinable.sub_lt D (n + 3)
      (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).inter
      (OMinimalStructure.IsDefinable.lt_add D (n + 3) (Fin.last (n + 2))
        (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc)
    have hAll := (OMinimalStructure.IsDefinable.imp
      (OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last (n + 1)))
      ((hIvl.inter hS').exists_snoc.inter (hIvl.inter hS'.compl).exists_snoc)).forall_snoc
    refine hAll.of_eq (Set.ext fun w ↦ ?_)
    simp only [Fr, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Fin.snoc_last, Fin.snoc_castSucc,
      and_assoc]
    rfl
  have hFr_eq : ∀ a : Fin n → ℝ,
      {y : ℝ | Fin.snoc a y ∈ Fr} = frontier {y : ℝ | φ.Realize (Sum.elim a ![y])} := by
    intro a
    let Sa : Set ℝ := {y : ℝ | φ.Realize (Sum.elim a ![y])}
    have hS_a : ∀ y : ℝ, Fin.snoc a y ∈ S ↔ y ∈ Sa := fun y ↦ by
      simp [S, Sa, Fin.init_snoc, Fin.snoc_last]
    ext y
    simp only [Fr, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, hS_a, frontier, mem_sdiff,
      Metric.mem_closure_iff, Real.dist_eq, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff,
      not_exists, not_and]
    constructor
    · intro h
      refine ⟨fun ε hε ↦ ?_, fun ε hε hsub ↦ ?_⟩
      · obtain ⟨y₁, h1, h2, hy₁⟩ := (h ε hε).1
        exact ⟨y₁, hy₁, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · obtain ⟨y₂, h1, h2, hy₂⟩ := (h ε hε).2
        exact hy₂ (hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    · rintro ⟨hcl, hni⟩ ε hε
      constructor
      · obtain ⟨y₁, hy₁, hdist⟩ := hcl ε hε
        rw [abs_lt] at hdist
        exact ⟨y₁, by linarith, by linarith, hy₁⟩
      · have hnot := hni ε hε
        rw [Set.not_subset] at hnot
        obtain ⟨y₂, hy₂_ball, hy₂_not⟩ := hnot
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy₂_ball
        exact ⟨y₂, by linarith, by linarith, hy₂_not⟩
  have hFr_fin : ∀ a : Fin n → ℝ, {y : ℝ | Fin.snoc a y ∈ Fr}.Finite := fun a ↦ by
    rw [hFr_eq a]
    have hSa_def : (Set.univ : Set ℝ).Definable₁ (realExpansion F)
        {y : ℝ | φ.Realize (Sum.elim a ![y])} := by
      refine Set.definable_iff_exists_formula_sum.mpr ⟨φ.relabel
        (Sum.elim (fun i ↦ Sum.inl ⟨a i, trivial⟩) Sum.inr), Set.ext fun v ↦ ?_⟩
      simp only [mem_ofPred_eq, Formula.realize_relabel]
      exact iff_of_eq (congrArg φ.Realize (funext fun p ↦ match p with
        | Sum.inl _ => rfl
        | Sum.inr j => by rw [Subsingleton.elim j 0]; rfl))
    exact (hOmin.isFiniteUnionOfPointsAndIntervals_of_definable₁ hSa_def).finite_frontier
  obtain ⟨N, hN⟩ := D.exists_encard_le_of_forall_finite hFr hFr_fin
  refine ⟨N + 1, fun a ↦ hasIntervalComplexityLe_of_frontier_encard_le ?_⟩
  rw [← hFr_eq a]; exact hN a

end Real
