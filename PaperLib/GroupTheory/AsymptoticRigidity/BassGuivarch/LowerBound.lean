module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank

import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Degree
import Mathlib.GroupTheory.Schreier

/-!
# The Bass–Guivarc'h Polynomial Growth Lower Bound

Pure-proof under standard Lean axioms of the Bass–Guivarc'h polynomial growth lower bound via
rationally independent
simple commutators in the lower central series factors $\gamma_k(H) / \gamma_{k+1}(H)$ and
base-$n$ multilinear word expansions (`Group.exists_cayleyGrowth_lower_bound_bassGuivarchStepSum`).

## Main declarations

* `Group.exists_cayleyGrowth_lower_bound_bassGuivarchStepSum`: unconditional (Lean with standard
  axioms) lower bound
  $c_1 n^{D_{\mathrm{BG}}(\Gamma, s)} \le \gamma_{G, S}(n)$ for any finite-index subgroup
  $\Gamma \le G$ and step parameter $s \in \mathbb{N}$.
-/

@[expose] public section

open Set
open scoped Pointwise commutatorElement TensorProduct

namespace Group

/-! ### Bass–Guivarc'h Lower Bound via Simple Commutators -/

section BassGuivarchLowerBound

open PaperLib.Group
open scoped PaperLib.Group

private def simpleComm {H : Type*} [Group H] : ∀ k : ℕ, (Fin (k + 1) → H) → H
  | 0, f => f 0
  | k + 1, f => ⁅f 0, simpleComm k (Fin.tail f)⁆

private lemma simpleComm_mem {H : Type*} [Group H] :
    ∀ (k : ℕ) (f : Fin (k + 1) → H), simpleComm k f ∈ lowerCentralSeriesOne H (k + 1)
  | 0, f => mem_lowerCentralSeriesOne_one (f 0)
  | k + 1, f => comm_mem_lowerCentralSeriesOne_succ (f 0) (simpleComm_mem k (Fin.tail f))

private def simpleCommFactor {H : Type*} [Group H] (k : ℕ) (f : Fin (k + 1) → H) :
    LowerCentralFactor H (k + 1) := QuotientGroup.mk ⟨simpleComm k f, simpleComm_mem k f⟩

private lemma simpleCommFactor_succ {H : Type*} [Group H] (k : ℕ) (f : Fin (k + 2) → H) :
    simpleCommFactor (k + 1) f = lowerCentralPairing H (Nat.succ_pos k)
      (QuotientGroup.mk ⟨f 0, mem_lowerCentralSeriesOne_one (f 0)⟩)
      (simpleCommFactor k (Fin.tail f)) := by
  rw [simpleCommFactor, simpleCommFactor, lowerCentralPairing_mk_mk]; rfl

private lemma simpleCommFactor_pow {H : Type*} [Group H] :
    ∀ (k : ℕ) (f : Fin (k + 1) → H) (e : Fin (k + 1) → ℕ),
      simpleCommFactor k (fun i ↦ f i ^ e i) = (simpleCommFactor k f) ^ (∏ i : Fin (k + 1), e i)
  | 0, f, e => by
    rw [simpleCommFactor, simpleCommFactor, Fin.prod_univ_one, ← QuotientGroup.mk_pow]; congr 1
  | k + 1, f, e => by
    rw [simpleCommFactor_succ, simpleCommFactor_succ, Fin.prod_univ_succ]
    have htail : Fin.tail (fun i : Fin (k + 2) ↦ f i ^ e i) =
        fun j : Fin (k + 1) ↦ (Fin.tail f j) ^ (e j.succ) := funext fun _ ↦ rfl
    rw [htail, simpleCommFactor_pow k (Fin.tail f) (fun j ↦ e j.succ), map_pow]
    have hpow0 : (QuotientGroup.mk ⟨f 0 ^ e 0, mem_lowerCentralSeriesOne_one _⟩ :
        LowerCentralFactor H 1) = (QuotientGroup.mk ⟨f 0, mem_lowerCentralSeriesOne_one _⟩) ^ e 0 :=
      by rw [← QuotientGroup.mk_pow]; congr 1
    rw [hpow0, map_pow, MonoidHom.pow_apply, ← pow_mul]

private lemma inv_mem_cayleyBall {H : Type*} [Group H] {T : Set H} (hinv : T⁻¹ = T) :
    ∀ {n : ℕ} {x : H}, x ∈ cayleyBall T n → x⁻¹ ∈ cayleyBall T n
  | 0, x, hx => by rw [cayleyBall_zero, Set.mem_singleton_iff] at hx ⊢; rw [hx, inv_one]
  | n + 1, _, hx => by
    rw [cayleyBall_succ] at hx; rcases hx with ⟨a, ha, b, hb, rfl⟩
    rw [mul_inv_rev, show n + 1 = 1 + n by omega, cayleyBall_add, cayleyBall_one]
    exact ⟨b⁻¹, hinv ▸ Set.inv_mem_inv.mpr hb, a⁻¹, inv_mem_cayleyBall hinv ha, rfl⟩

private lemma pow_mem_cayleyBall {H : Type*} [Group H] {T : Set H} (h1 : (1 : H) ∈ T) {x : H}
    (hx : x ∈ T) {m n : ℕ} (hmn : m ≤ n) : x ^ m ∈ cayleyBall T n :=
  cayleyBall_mono h1 hmn <| by
    clear hmn
    induction m with
    | zero => rw [pow_zero, cayleyBall_zero]; exact Set.mem_singleton 1
    | succ k ih => rw [pow_succ, cayleyBall_succ]; exact ⟨x ^ k, ih, x, hx, rfl⟩

private lemma list_prod_mem_cayleyBall {H : Type*} [Group H] {T : Set H} {α : Type*}
    (g : α → H) (w : α → ℕ) (l : List α) (hw : ∀ a ∈ l, g a ∈ cayleyBall T (w a)) :
    (l.map g).prod ∈ cayleyBall T (l.map w).sum := by
  induction l with
  | nil => simp [cayleyBall_zero]
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, cayleyBall_add]
    exact Set.mul_mem_mul (hw a List.mem_cons_self) (ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb))

private def commLen : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 + 2 * commLen k

private lemma simpleComm_pow_mem_cayleyBall {H : Type*} [Group H] {T : Set H}
    (hT : IsFiniteSymmGenSet T) :
    ∀ (k : ℕ) (f : Fin (k + 1) → H) (_ : ∀ i, f i ∈ T) (e : Fin (k + 1) → ℕ) {n : ℕ}
      (_ : ∀ i, e i ≤ n), simpleComm k (fun i ↦ f i ^ e i) ∈ cayleyBall T (commLen k * n)
  | 0, f, hf, e, _, he => by
    rw [commLen, one_mul, simpleComm]; exact pow_mem_cayleyBall hT.one_mem (hf 0) (he 0)
  | k + 1, f, hf, e, n, he => by
    rw [simpleComm, commutatorElement_def, commLen]
    have ha := pow_mem_cayleyBall hT.one_mem (hf 0) (he 0)
    have hb := simpleComm_pow_mem_cayleyBall hT k (Fin.tail f) (fun j ↦ hf j.succ)
      (fun j ↦ e j.succ) (fun j ↦ he j.succ)
    rw [show (2 + 2 * commLen k) * n = n + commLen k * n + n + commLen k * n by ring,
      cayleyBall_add, cayleyBall_add, cayleyBall_add]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ha hb)
      (inv_mem_cayleyBall hT.inv_eq_self ha)) (inv_mem_cayleyBall hT.inv_eq_self hb)

private lemma base_n_expansion {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k m : ℕ), m < n ^ (k + 1) → ∑ j : Fin (k + 1), ((m / n ^ j.val) % n) * n ^ j.val = m
  | 0, m, hm => by
    rw [Fin.sum_univ_one]; change (m / n ^ 0 % n) * n ^ 0 = m
    rw [pow_zero, Nat.div_one, mul_one]; exact Nat.mod_eq_of_lt (by simpa using hm)
  | k + 1, m, hm => by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hq_lt : m / n < n ^ (k + 1) := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [pow_succ] at hm)
    rw [show ∑ j : Fin (k + 1), (m / n ^ (j.val + 1) % n) * n ^ (j.val + 1) =
        n * ∑ j : Fin (k + 1), ((m / n) / n ^ j.val % n) * n ^ j.val by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.div_div_eq_div_mul, pow_succ']; ring,
      base_n_expansion hn k (m / n) hq_lt, add_comm, Nat.div_add_mod]

private lemma prod_base_exp (k n d : ℕ) (j : Fin (k + 1)) :
    ∏ i : Fin (k + 1), (if i.val < j.val then n else if i.val = j.val then d else 1) =
      d * n ^ j.val := by
  induction k with
  | zero => rw [Fin.eq_zero j]; simp
  | succ m ih =>
    rw [Fin.prod_univ_succ]; refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_succ, Nat.not_lt_zero,
        Nat.succ_ne_zero, Finset.prod_const_one, mul_one, pow_zero]
    · simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        Nat.succ_lt_succ_iff, Nat.succ_inj]; rw [ih j', pow_succ']; ring

private lemma list_prod_finRange {M : Type*} [CommMonoid M] (n : ℕ) (g : Fin n → M) :
    ((List.finRange n).map g).prod = ∏ j : Fin n, g j := by
  rw [← Fin.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma list_sum_finRange (n : ℕ) (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ j : Fin n, g j := by
  rw [← Fin.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma sum_fin_succ_eq_Icc (s : ℕ) (g : ℕ → ℕ) :
    ∑ k' : Fin s, g (k'.val + 1) = ∑ k ∈ Finset.Icc 1 s, g k :=
  Finset.sum_bij (fun k' _ ↦ k'.val + 1) (fun k' _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k'.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
      by dsimp only; have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ rfl)

private lemma exists_commPowerWord {H : Type*} [Group H] {T : Set H} (hT : IsFiniteSymmGenSet T)
    (k : ℕ) (f : Fin (k + 1) → H) (hf : ∀ i, f i ∈ T) {n m : ℕ} (hn : 1 ≤ n)
    (hm : m < n ^ (k + 1)) :
    ∃ w : ↥(lowerCentralSeriesOne H (k + 1)),
      w.val ∈ cayleyBall T ((k + 1) * commLen k * n) ∧
      (QuotientGroup.mk w : LowerCentralFactor H (k + 1)) = (simpleCommFactor k f) ^ m := by
  let e : Fin (k + 1) → Fin (k + 1) → ℕ := fun j i ↦
    if i.val < j.val then n else if i.val = j.val then (m / n ^ j.val) % n else 1
  let u : Fin (k + 1) → ↥(lowerCentralSeriesOne H (k + 1)) := fun j ↦
    ⟨simpleComm k (fun i ↦ f i ^ e j i), simpleComm_mem k _⟩
  let w : ↥(lowerCentralSeriesOne H (k + 1)) := ((List.finRange (k + 1)).map u).prod
  refine ⟨w, ?_, ?_⟩
  · have h1 := list_prod_mem_cayleyBall (fun j ↦ (u j).val) (fun _ ↦ commLen k * n)
      (List.finRange (k + 1)) fun j _ ↦ simpleComm_pow_mem_cayleyBall hT k f hf (e j) fun i ↦ by
        dsimp only [e]; split_ifs <;> [exact le_rfl; exact (Nat.mod_lt _ hn).le; exact hn]
    have hcoe : w.val = ((List.finRange (k + 1)).map fun j ↦ (u j).val).prod := by
      change (lowerCentralSeriesOne H (k + 1)).subtype w = _
      dsimp only [w]; rw [map_list_prod, List.map_map]; rfl
    rw [hcoe]; simpa [List.map_const', mul_assoc] using h1
  · let π := QuotientGroup.mk'
      ((lowerCentralSeriesOne H (k + 2)).subgroupOf (lowerCentralSeriesOne H (k + 1)))
    change π ((List.finRange (k + 1)).map u).prod = (simpleCommFactor k f) ^ m
    rw [map_list_prod, List.map_map, list_prod_finRange]
    have hterm (j : Fin (k + 1)) :
        (π ∘ u) j = (simpleCommFactor k f) ^ (((m / n ^ j.val) % n) * n ^ j.val) := by
      change simpleCommFactor k (fun i ↦ f i ^ e j i) = _; rw [simpleCommFactor_pow, prod_base_exp]
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum, base_n_expansion hn k m hm]

private lemma closure_range_simpleCommFactor {H : Type*} [Group H] {T : Set H}
    (hT : Subgroup.closure T = ⊤) :
    ∀ k : ℕ, Subgroup.closure
      (Set.range fun f : Fin (k + 1) → T ↦ simpleCommFactor k (fun i ↦ (f i).val)) = ⊤
  | 0 => by
    let φ : H →* LowerCentralFactor H 1 := (QuotientGroup.mk' _).comp
      { toFun := fun g ↦ ⟨g, mem_lowerCentralSeriesOne_one g⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have himg : φ '' T = Set.range fun f : Fin 1 → T ↦ simpleCommFactor 0 (fun i ↦ (f i).val) :=
      Set.ext fun _ ↦ ⟨fun ⟨t, ht, h⟩ ↦ ⟨fun _ ↦ ⟨t, ht⟩, h⟩, fun ⟨f, h⟩ ↦ ⟨(f 0).val,
          (f 0).property, h⟩⟩
    rw [← himg, ← MonoidHom.map_closure, hT,
      Subgroup.map_top_of_surjective φ fun q ↦ QuotientGroup.induction_on q fun ⟨g, _⟩ ↦ ⟨g, rfl⟩]
  | k + 1 => by
    let K := Subgroup.closure
      (Set.range fun f : Fin (k + 2) → T ↦ simpleCommFactor (k + 1) (fun i ↦ (f i).val))
    refine top_unique ?_
    rw [← closure_range_lowerCentralPairing (Nat.succ_pos k), Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩; let B := lowerCentralPairing H (Nat.succ_pos k)
    have hv_fixed : ∀ t : T, B
        (QuotientGroup.mk ⟨t.val, mem_lowerCentralSeriesOne_one t.val⟩) v ∈ K :=
      fun t ↦ (show (⊤ : Subgroup (LowerCentralFactor H (k + 1))) ≤
          K.comap (B (QuotientGroup.mk ⟨t.val, mem_lowerCentralSeriesOne_one t.val⟩)) by
        rw [← closure_range_simpleCommFactor hT k, Subgroup.closure_le]
        rintro _ ⟨g, rfl⟩; refine Subgroup.subset_closure ⟨Fin.cons (α := fun _ ↦ T) t g, ?_⟩
        dsimp only; rw [simpleCommFactor_succ]
        rw [show Fin.tail (fun i : Fin (k + 2) ↦ (Fin.cons (α := fun _ ↦ T) t g i).val) =
          fun j : Fin (k + 1) ↦ (g j).val from funext fun j ↦ by simp [Fin.tail]]; rfl) trivial
    exact (show (⊤ : Subgroup (LowerCentralFactor H 1)) ≤ K.comap ((MonoidHom.eval v).comp B) by
      rw [← closure_range_simpleCommFactor hT 0, Subgroup.closure_le]
      rintro _ ⟨f, rfl⟩; exact hv_fixed (f 0)) trivial

private lemma exists_independent_simpleComm {H : Type*} [Group H] {T : Set H}
    (hT_fin : T.Finite) (hT : Subgroup.closure T = ⊤) (k : ℕ) :
    ∃ f : Fin (lowerCentralFactorRank H (k + 1)) → Fin (k + 1) → H, (∀ i j, f i j ∈ T) ∧
      Function.Injective fun a : Fin (lowerCentralFactorRank H (k + 1)) → ℕ ↦
        ∏ i : Fin (lowerCentralFactorRank H (k + 1)), (simpleCommFactor k (f i)) ^ (a i) := by
  classical
  let Q := LowerCentralFactor H (k + 1); let V := ℚ ⊗[ℤ] Additive Q
  set r : ℕ := lowerCentralFactorRank H (k + 1)
  let ι : Q → V := fun q ↦ (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul q
  have hι_mul (x y : Q) : ι (x * y) = ι x + ι y := by simp [ι, TensorProduct.tmul_add]
  have hι_pow (x : Q) (m : ℕ) : ι (x ^ m) = (m : ℚ) • ι x := by
    induction m with
    | zero => simp [ι]
    | succ m ih => rw [pow_succ, hι_mul, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hι_prod (s : Finset (Fin r)) (h : Fin r → Q) : ι (∏ i ∈ s, h i) = ∑ i ∈ s, ι (h i) := by
    induction s using Finset.induction_on with
    | empty => simp [ι]
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, hι_mul, ih]
  let E : Set Q := Set.range fun g : Fin (k + 1) → T ↦ simpleCommFactor k (fun j ↦ (g j).val)
  have hspan : Submodule.span ℚ (ι '' E) = ⊤ := eq_top_iff.mpr fun v _ ↦
    TensorProduct.inductionOn v (fun c a ↦ by
      have hmem (q : Q) : ι q ∈ Submodule.span ℚ (ι '' E) :=
        Subgroup.closure_induction (p := fun x _ ↦ ι x ∈ Submodule.span ℚ (ι '' E))
          (fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩) (by simp [ι])
          (fun _ _ _ _ hx hy ↦ by rw [hι_mul]; exact Submodule.add_mem _ hx hy)
          (fun x _ hx ↦ by
            rw [show ι x⁻¹ = -ι x by simp [ι, ofMul_inv, TensorProduct.tmul_neg]]
            exact Submodule.neg_mem _ hx)
          ((closure_range_simpleCommFactor hT k).symm ▸ Subgroup.mem_top q)
      rw [show c ⊗ₜ[ℤ] a = c • ι (Additive.toMul a) by
        dsimp only [ι]; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl]
      exact Submodule.smul_mem _ c (hmem (Additive.toMul a)))
      (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  have hfinV : Module.Finite ℚ V :=
    have : Finite T := hT_fin.to_subtype
    Module.Finite.of_fg_top ⟨((Set.finite_range _).image ι).toFinset, by simpa [E] using hspan⟩
  obtain ⟨B, hB_sub, hB_span, hB_lin⟩ := exists_linearIndependent ℚ (ι '' E)
  let bas : Module.Basis B ℚ V :=
    Module.Basis.mk hB_lin (by rw [Subtype.range_coe, hB_span, hspan])
  have : Finite B := Module.Finite.finite_basis bas; have _ : Fintype B := Fintype.ofFinite B
  let eqB : Fin r ≃ B :=
    (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis bas]; rfl)).symm
  choose g hg using (fun i : Fin r ↦ by
    obtain ⟨_, ⟨g, rfl⟩, hq⟩ := hB_sub (eqB i).property; exact ⟨g, hq⟩ :
    ∀ i : Fin r, ∃ g : Fin (k + 1) → T, ι (simpleCommFactor k fun j ↦ (g j).val) = (eqB i).val)
  refine ⟨fun i j ↦ (g i j).val, fun i j ↦ (g i j).property, fun a b hab ↦ ?_⟩
  have hι_eq := congrArg ι hab; dsimp only at hι_eq
  rw [hι_prod, hι_prod] at hι_eq; simp_rw [hι_pow, hg] at hι_eq
  have hsub0 : ∑ i : Fin r, ((a i : ℚ) - (b i : ℚ)) • (eqB i).val = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hι_eq, sub_self]
  exact funext fun i ↦ Nat.cast_injective (R := ℚ) (sub_eq_zero.mp <|
    Fintype.linearIndependent_iff.mp (hB_lin.comp eqB eqB.injective) _ hsub0 i)

private lemma exists_cayleyGrowth_lower_bound_self {H : Type*} [Group H] {T : Set H}
    (hT : IsFiniteSymmGenSet T) (s : ℕ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ bassGuivarchStepSum H s ≤ (cayleyGrowth T n : ℝ) := by
  let r : ℕ → ℕ := lowerCentralFactorRank H
  choose f hfT hf_inj using fun k' : Fin s ↦
    exists_independent_simpleComm (H := H) hT.finite hT.closure_eq_top k'.val
  let L₀ : ℕ := max 1 (∑ k' : Fin s, r (k'.val + 1) * (k'.val + 1) * commLen k'.val)
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hstep (n : ℕ) (hn : 1 ≤ n) : n ^ bassGuivarchStepSum H s ≤ cayleyGrowth T (L₀ * n) := by
    classical
    let Dom := ∀ k' : Fin s, Fin (r (k'.val + 1)) → Fin (n ^ (k'.val + 1))
    choose word hword_ball hword_mk using fun (k' : Fin s) (i : Fin (r (k'.val + 1)))
        (m : Fin (n ^ (k'.val + 1))) ↦ exists_commPowerWord hT k'.val (f k' i) (hfT k' i) hn m.isLt
    let levelProd (k' : Fin s) (α : Dom) : ↥(lowerCentralSeriesOne H (k'.val + 1)) :=
      ((List.finRange (r (k'.val + 1))).map fun i ↦ word k' i (α k' i)).prod
    let totalProd (α : Dom) : H := ((List.finRange s).map fun k' ↦ (levelProd k' α).val).prod
    have htotal_ball (α : Dom) : totalProd α ∈ cayleyBall T (L₀ * n) := by
      have h1 := list_prod_mem_cayleyBall (fun k' ↦ (levelProd k' α).val)
        (fun k' ↦ r (k'.val + 1) * (k'.val + 1) * commLen k'.val * n) (List.finRange s)
        fun k' _ ↦ by
          have hb := list_prod_mem_cayleyBall (fun i ↦ (word k' i (α k' i)).val)
            (fun _ ↦ (k'.val + 1) * commLen k'.val * n) (List.finRange (r (k'.val + 1)))
            fun i _ ↦ hword_ball k' i (α k' i)
          have hcoe : (levelProd k' α).val =
              ((List.finRange (r (k'.val + 1))).map fun i ↦ (word k' i (α k' i)).val).prod := by
            change (lowerCentralSeriesOne H (k'.val + 1)).subtype (levelProd k' α) = _
            dsimp only [levelProd]; rw [map_list_prod, List.map_map]; rfl
          rw [hcoe]; simpa [List.map_const', mul_assoc] using hb
      rw [list_sum_finRange, ← Finset.sum_mul] at h1
      exact cayleyBall_mono hT.one_mem (Nat.mul_le_mul_right n (le_max_right _ _)) h1
    have htotal_inj : Function.Injective totalProd := fun α β hab ↦ by
      have hlevel_eq : ∀ j : ℕ, (hj : j < s) → α ⟨j, hj⟩ = β ⟨j, hj⟩ := fun j ↦ by
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          intro hj; let k₀ : Fin s := ⟨j, hj⟩
          let tailP (γ : Dom) : H :=
            (((List.finRange s).drop (j + 1)).map fun k' ↦ (levelProd k' γ).val).prod
          have hdecomp (γ : Dom) : totalProd γ =
              (((List.finRange s).take j).map fun k' ↦ (levelProd k' γ).val).prod *
                ((levelProd k₀ γ).val * tailP γ) := by
            have hsplit : List.finRange s =
                (List.finRange s).take j ++ k₀ :: (List.finRange s).drop (j + 1) := by
              conv_lhs => rw [← List.take_append_drop j (List.finRange s)]
              rw [List.drop_eq_getElem_cons (by simp [hj]), List.getElem_finRange]; rfl
            dsimp only [totalProd, tailP]; conv_lhs => rw [hsplit]
            rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          have hpref_eq : ((List.finRange s).take j).map (fun k' ↦ (levelProd k' α).val) =
              ((List.finRange s).take j).map (fun k' ↦ (levelProd k' β).val) :=
            List.map_congr_left fun k' hk' ↦ by
              obtain ⟨t, ht, htk⟩ := List.mem_iff_getElem.mp hk'
              rw [List.getElem_take, List.getElem_finRange] at htk
              have hlt : k'.val < j := by
                have ht' : t < j := lt_of_lt_of_le (by simpa using ht) (Nat.min_le_left j s)
                have hval : t = k'.val := by simpa using congrArg Fin.val htk
                omega
              have hαβ := ih k'.val hlt k'.isLt
              exact congrArg Subtype.val (by dsimp only [levelProd]; rw [hαβ])
          have hcancel : (levelProd k₀ α).val * tailP α = (levelProd k₀ β).val * tailP β := by
            rw [hdecomp α, hdecomp β, hpref_eq] at hab; exact mul_left_cancel hab
          have hsuff_mem (γ : Dom) : tailP γ ∈ lowerCentralSeriesOne H (j + 2) :=
            Subgroup.list_prod_mem _ fun x hx ↦ by
              obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
              obtain ⟨t, _, htk⟩ := List.mem_iff_getElem.mp hk'
              rw [List.getElem_drop, List.getElem_finRange] at htk
              have hval : j + 1 + t = k'.val := by simpa using congrArg Fin.val htk
              exact lowerCentralSeriesOne_antitone H (by omega) (levelProd k' γ).property
          have hq_eq : (QuotientGroup.mk (levelProd k₀ α) : LowerCentralFactor H (j + 1)) =
              QuotientGroup.mk (levelProd k₀ β) := QuotientGroup.eq.mpr <| by
            rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv,
              show (levelProd k₀ α).val⁻¹ * (levelProd k₀ β).val = tailP α * (tailP β)⁻¹ from
                inv_mul_eq_iff_eq_mul.mpr <| mul_right_cancel (b := tailP β)
                  (by rw [mul_assoc, inv_mul_cancel_right, hcancel])]
            exact mul_mem (hsuff_mem α) (inv_mem (hsuff_mem β))
          have hmk_level (γ : Dom) :
              (QuotientGroup.mk (levelProd k₀ γ) : LowerCentralFactor H (j + 1)) =
                ∏ i : Fin (r (k₀.val + 1)), (simpleCommFactor k₀.val (f k₀ i)) ^ (γ k₀ i).val := by
            let π := QuotientGroup.mk' ((lowerCentralSeriesOne H (k₀.val + 2)).subgroupOf
              (lowerCentralSeriesOne H (k₀.val + 1)))
            change π ((List.finRange (r (k₀.val + 1))).map fun i ↦ word k₀ i (γ k₀ i)).prod = _
            rw [map_list_prod, List.map_map, list_prod_finRange]
            exact Finset.prod_congr rfl fun i _ ↦ hword_mk k₀ i (γ k₀ i)
          rw [hmk_level α, hmk_level β] at hq_eq
          exact funext fun i ↦ Fin.ext (congrFun (hf_inj k₀ hq_eq) i)
      exact funext fun k' ↦ hlevel_eq k'.val k'.isLt
    have hcard_dom : Fintype.card Dom = n ^ bassGuivarchStepSum H s := by
      simp only [Dom, Fintype.card_pi, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
        bassGuivarchStepSum_def, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← sum_fin_succ_eq_Icc s fun k ↦ k * r k]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [← hcard_dom, show Fintype.card Dom = (Set.univ : Set Dom).ncard by simp,
      ← Set.ncard_image_of_injective Set.univ htotal_inj, cayleyGrowth_def, ← cayleyBall_def]
    exact Set.ncard_le_ncard (by rintro _ ⟨α, -, rfl⟩; exact htotal_ball α)
      (finite_cayleyBall hT.finite (L₀ * n))
  exact exists_lower_bound_of_growthLe (D := bassGuivarchStepSum H s)
    (growthLe_iff.mpr ⟨L₀, hL₀, fun n hn ↦ (hstep n hn).trans (Nat.le_mul_of_pos_left _ hL₀)⟩)
    (fun _ _ h ↦ cayleyGrowth_mono hT.finite hT.one_mem h)
    (fun n ↦ one_le_cayleyGrowth hT.finite hT.one_mem n)
    zero_lt_one (fun n _ ↦ by rw [one_mul]; exact_mod_cast le_rfl)

/-- **Bass–Guivarc'h Lower Bound** (unconditional (under standard Lean axioms)): for every group
  `G`,
finite symmetric
generating set `S` (`1 ∈ S`), finite-index subgroup `Γ ≤ G`, and step `s : ℕ`, there exists
`c₁ > 0` such that `c₁ * n ^ (bassGuivarchStepSum Γ s) ≤ cayleyGrowth S n` for all `n ≥ 1`. -/
theorem exists_cayleyGrowth_lower_bound_bassGuivarchStepSum {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (Γ : Subgroup G) [Γ.FiniteIndex] (s : ℕ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ bassGuivarchStepSum Γ s ≤ (cayleyGrowth S n : ℝ) := by
  have : Group.FG G := hS.fg; have : Group.FG Γ := inferInstance
  obtain ⟨T, hT⟩ := exists_isFiniteSymmGenSet Γ
  obtain ⟨c₁, hc₁, hlower⟩ := exists_cayleyGrowth_lower_bound_self hT s
  exact exists_lower_bound_of_growthLe
    (growthEquiv_iff.mp (growthEquiv_cayleyGrowth_of_finiteIndex hS hT)).1
    (fun _ _ h ↦ cayleyGrowth_mono hS.finite hS.one_mem h)
    (fun n ↦ one_le_cayleyGrowth hS.finite hS.one_mem n) hc₁ hlower

end BassGuivarchLowerBound
end Group
