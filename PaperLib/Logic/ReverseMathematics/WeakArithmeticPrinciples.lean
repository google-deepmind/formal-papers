module

public import PaperLib.Logic.ReverseMathematics.ArithmeticalComprehension
public import PaperLib.Logic.ReverseMathematics.ElementaryCut

import TauCeti.Computability.Hierarchy.One

/-!
# Reverse-Mathematical Principles, Primitive Recursion, and $\omega$-Model Bridges

Core reverse-mathematical closure principles over $\mathcal{L}_2^{\mathrm{exp}}$ models
$(M, \mathcal{S})$ of $\mathsf{RCA}_0^*$, $\mathsf{RCA}_0$, and $\mathsf{ACA}_0$, together with
the canonical $\omega$-model equivalences on $M = \mathbb{N}$: $\Delta^0_1$-CA Boolean and
$\Sigma^0_0$-graph closures, base-$2^K$ sequence prefixes and extensionality, bounded primitive
recursion in $\mathsf{I}\Sigma^0_0$ / $\mathsf{RCA}_0^*$, unbounded primitive recursion in
$\mathsf{I}\Sigma^0_1$ / $\mathsf{RCA}_0$, the $\omega$-model characterizations
`ModelsRCA0 ℕ 𝒮 ↔ IsTuringIdeal 𝒮` and `ModelsACA0 ℕ 𝒮 ↔ IsACA0Model 𝒮`, and separation
witnesses.

## Main declarations

- `ModelsDelta1CA.mem_of_isSigma0`, `ModelsDelta1CA.empty_mem`, `ModelsDelta1CA.univ_mem`,
  `ModelsDelta1CA.compl_mem`, `ModelsDelta1CA.union_mem`, `ModelsDelta1CA.inter_mem`,
  `ModelsDelta1CA.imp_mem`, `ModelsRCA0Star.isCodedFun_of_isSigma0`, `ExpArith.mPairMemFormula`,
  `ExpArith.mPairMemFormula_def`, `ExpArith.isSigma0_mPairMemFormula`,
  `ExpArith.holds_mPairMemFormula_iff`.
- `ExpArith.seqPrefix`, `ExpArith.seqPrefix_def`, `ExpArith.seqPrefix_lt`,
  `ExpArith.seqPrefix_zero`, `ExpArith.seqPrefix_eq_self`, `ExpArith.seqAt_seqPrefix`,
  `ExpArith.seqPrefix_append`, `ExpArith.seqPrefix_seqPrefix`, `ExpArith.seqPrefixEqFormula`,
  `ExpArith.seqPrefixEqFormula_def`, `ExpArith.isSigma0_seqPrefixEqFormula`,
  `ExpArith.holds_seqPrefixEqFormula_iff`, `ExpArith.seqAt_ext`.
- `ModelsISigma.exists_bounded_primRec`, `ModelsRCA0Star.exists_bounded_primRec`,
  `ModelsISigma.exists_primRec_trace`, `ModelsRCA0.exists_primRec_trace`.
- `modelsDelta1CA_nat_iff_isTuringIdeal`, `modelsRCA0Star_nat_iff_isTuringIdeal`,
  `modelsRCA0_nat_iff_isTuringIdeal`, `modelsACA0_nat_iff_isTuringIdeal_jump`,
  `isACA0Model_iff_isTuringIdeal_jump`, `modelsACA0_nat_iff_isACA0Model`,
  `modelsRCA0_nat_computableOmegaModel`, `not_modelsACA0_nat_computableOmegaModel`,
  `exists_modelsRCA0_not_modelsACA0`, `modelsRCA0Star_elemCut_and_not_modelsRCA0`.
-/

@[expose] public section

open scoped Computability
open TauCeti.Oracle.Single

section Delta1CABooleanAndPrefix

section Delta1CAClosures
variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

/-- Every $\Sigma^0_0$-definable set belongs to $\mathcal{S}$ under $\Delta^0_1$-comprehension. -/
theorem ModelsDelta1CA.mem_of_isSigma0 (hCA : ModelsDelta1CA M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma0) (v : Fin m → M) (S : Fin k → Set M)
    (hS : ∀ j, S j ∈ 𝒮) : {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮 :=
  hCA φ φ (.of_isSigma0 hφ) (.of_isSigma0 hφ) v S hS (fun _ ↦ Iff.rfl)

/-- Every model of $\Delta^0_1\text{-}\mathsf{CA}$ contains the empty set $\emptyset$. -/
theorem ModelsDelta1CA.empty_mem (hCA : ModelsDelta1CA M 𝒮) : (∅ : Set M) ∈ 𝒮 := by
  convert hCA.mem_of_isSigma0 .falsum .falsum Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) using 1
  ext; simp

/-- Every model of $\Delta^0_1\text{-}\mathsf{CA}$ contains the universe `Set.univ`. -/
theorem ModelsDelta1CA.univ_mem (hCA : ModelsDelta1CA M 𝒮) : (Set.univ : Set M) ∈ 𝒮 := by
  convert hCA.mem_of_isSigma0 .top .top Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) using 1
  ext; simp

/-- Every model of $\Delta^0_1\text{-}\mathsf{CA}$ is closed under set complements. -/
theorem ModelsDelta1CA.compl_mem (hCA : ModelsDelta1CA M 𝒮) {A : Set M} (hA : A ∈ 𝒮) :
    Aᶜ ∈ 𝒮 := by
  convert hCA.mem_of_isSigma0 (.not (.mem 0 (.var 0))) (.not (.mem _ _)) Fin.elim0 ![A]
    (fun j ↦ by fin_cases j; exact hA) using 1
  ext x; simp [show Fin.snoc (α := fun _ ↦ M) Fin.elim0 x 0 = x from rfl]

/-- Every model of $\Delta^0_1\text{-}\mathsf{CA}$ is closed under binary unions. -/
theorem ModelsDelta1CA.union_mem (hCA : ModelsDelta1CA M 𝒮) {A B : Set M}
    (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) : A ∪ B ∈ 𝒮 := by
  convert hCA.mem_of_isSigma0 (.or (.mem 0 (.var 0)) (.mem 1 (.var 0))) (.or (.mem _ _) (.mem _ _))
    Fin.elim0 ![A, B] (fun j ↦ by fin_cases j <;> assumption) using 1
  ext x; simp [show Fin.snoc (α := fun _ ↦ M) Fin.elim0 x 0 = x from rfl]

/-- Every model of $\Delta^0_1\text{-}\mathsf{CA}$ is closed under binary intersections. -/
theorem ModelsDelta1CA.inter_mem (hCA : ModelsDelta1CA M 𝒮) {A B : Set M}
    (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) : A ∩ B ∈ 𝒮 := by
  convert hCA.mem_of_isSigma0 (.and (.mem 0 (.var 0)) (.mem 1 (.var 0)))
    (.and (.mem _ _) (.mem _ _)) Fin.elim0 ![A, B] (fun j ↦ by fin_cases j <;> assumption) using 1
  ext x; simp [show Fin.snoc (α := fun _ ↦ M) Fin.elim0 x 0 = x from rfl]

/-- Every model of $\Delta^0_1\text{-}\mathsf{CA}$ is closed under pointwise implication sets
$\{x \in M \mid x \in A \to x \in B\}$. -/
theorem ModelsDelta1CA.imp_mem (hCA : ModelsDelta1CA M 𝒮) {A B : Set M}
    (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) : {x : M | x ∈ A → x ∈ B} ∈ 𝒮 := by
  convert hCA.mem_of_isSigma0 (.imp (.mem 0 (.var 0)) (.mem 1 (.var 0)))
    (.imp (.mem _ _) (.mem _ _)) Fin.elim0 ![A, B] (fun j ↦ by fin_cases j <;> assumption) using 1
  ext x; simp [show Fin.snoc (α := fun _ ↦ M) Fin.elim0 x 0 = x from rfl]

/-- Every total function whose graph is $\Sigma^0_0$-definable over a model of $\mathsf{RCA}_0^*$
is coded in $\mathcal{S}$. -/
theorem ModelsRCA0Star.isCodedFun_of_isSigma0 (hRCA : ModelsRCA0Star M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 2) k) (hφ : φ.IsSigma0) (v : Fin m → M) (S : Fin k → Set M)
    (hS : ∀ j, S j ∈ 𝒮) (f : M → M)
    (hgraph : ∀ x y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S ↔ f x = y) :
    IsCodedFun M 𝒮 f :=
  hRCA.isCodedFun_of_delta1 φ φ (.of_isSigma0 hφ) (.of_isSigma0 hφ) v S hS f hgraph
    (fun _ _ ↦ Iff.rfl)

end Delta1CAClosures

namespace ExpArith

/-- $\Sigma^0_0$ formula expressing `mPair tx ty ∈ S j`. -/
def mPairMemFormula {m k : ℕ} (j : Fin k) (tx ty : L2Term m) : L2Formula m k :=
  L2Formula.bdExLe (.add (.mul (.add tx ty) (.add (.add tx ty) .one)) (.mul (.add .one .one) ty))
    (.and (mPairEqFormula tx.lift ty.lift (.var (Fin.last m))) (.mem j (.var (Fin.last m))))

/-- Definitional unfolding of `ExpArith.mPairMemFormula`. -/
theorem mPairMemFormula_def {m k : ℕ} (j : Fin k) (tx ty : L2Term m) :
    mPairMemFormula j tx ty = L2Formula.bdExLe
      (.add (.mul (.add tx ty) (.add (.add tx ty) .one)) (.mul (.add .one .one) ty))
      (.and (mPairEqFormula tx.lift ty.lift (.var (Fin.last m)))
        (.mem j (.var (Fin.last m)))) := rfl

/-- `mPairMemFormula` is $\Sigma^0_0$. -/
theorem isSigma0_mPairMemFormula {m k : ℕ} (j : Fin k) (tx ty : L2Term m) :
    (mPairMemFormula j tx ty).IsSigma0 :=
  .bdExLe _ (.and (isSigma0_mPairEqFormula _ _ _) (.mem _ _))

/-- Semantic characterization of `mPairMemFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_mPairMemFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (j : Fin k) (tx ty : L2Term m) (v : Fin m → M)
    (S : Fin k → Set M) :
    (mPairMemFormula j tx ty).Holds v S ↔ mPair (tx.eval v) (ty.eval v) ∈ S j := by
  simp only [mPairMemFormula_def, L2Formula.holds_bdExLe, L2Formula.holds_and,
    holds_mPairEqFormula_iff hI0, L2Formula.holds_mem, L2Term.eval_lift, L2Term.eval_var,
    L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, one_add_one_eq_two, Fin.snoc_last]
  refine ⟨fun ⟨_, _, heq, hp⟩ ↦ heq ▸ hp, fun hp ↦ ⟨mPair (tx.eval v) (ty.eval v), ?_, rfl, hp⟩⟩
  rw [(mPair_eq_iff hI0).mp rfl]
  calc mPair (tx.eval v) (ty.eval v) = 1 * mPair (tx.eval v) (ty.eval v) := (one_mul _).symm
    _ ≤ 2 * mPair (tx.eval v) (ty.eval v) := mul_le_mul_of_nonneg_right
      (show (1 : M) ≤ 2 by rw [← one_add_one_eq_two]; exact le_self_add) zero_le

section SeqPrefix
variable {M : Type*} [ExpArith M]

/-- Length-$t$ prefix code of a base-$2^K$ sequence code $c$: `modM c (exp2 (K * t))`. -/
noncomputable def seqPrefix (K c t : M) : M := modM c (exp2 (K * t))

/-- Definitional unfolding of `ExpArith.seqPrefix`. -/
theorem seqPrefix_def (K c t : M) : seqPrefix K c t = modM c (exp2 (K * t)) := rfl

/-- Upper bound `seqPrefix K c t < exp2 (K * t)` under $\mathsf{I}\Sigma^0_0$. -/
theorem seqPrefix_lt {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (K c t : M) :
    seqPrefix K c t < exp2 (K * t) := modM_lt hI0 (exp2_pos (K * t))

/-- The length-$0$ prefix of any sequence code is $0$. -/
@[simp, grind =] theorem seqPrefix_zero (K c : M) : seqPrefix K c 0 = 0 := by
  rw [seqPrefix_def, mul_zero, exp2_zero]
  exact (divM_eq_and_modM_eq (q := c) (r := 0) (by simp) zero_lt_one).2

/-- Any sequence code $c < 2^{K t}$ equals its own length-$t$ prefix. -/
theorem seqPrefix_eq_self {K c t : M} (hc : c < exp2 (K * t)) : seqPrefix K c t = c :=
  (divM_eq_and_modM_eq (q := 0) (r := c) (by simp) hc).2

/-- Extracting coordinate $i < t$ from `seqPrefix K c t` agrees with `seqAt K c i`. -/
theorem seqAt_seqPrefix {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {K c t i : M} (hi : i < t) :
    seqAt K (seqPrefix K c t) i = seqAt K c i := by
  obtain ⟨d, hd⟩ := exists_add_of_le (add_one_le_iff.mpr hi)
  set R := seqPrefix K c t; set Q := divM c (exp2 (K * t))
  set q := divM R (exp2 (K * i)); set r := modM R (exp2 (K * i))
  have hcQR : exp2 (K * t) * Q + R = c := mul_divM_add_modM hI0 (exp2_pos (K * t))
  have hRqr : exp2 (K * i) * q + r = R := mul_divM_add_modM hI0 (exp2_pos (K * i))
  have hkt : K * t = K * i + (K + K * d) := by rw [hd]; ring
  have hdiv : divM c (exp2 (K * i)) = q + exp2 K * (exp2 (K * d) * Q) := by
    refine (divM_eq_and_modM_eq (r := r) ?_ (modM_lt hI0 (exp2_pos (K * i)))).1
    calc c = exp2 (K * t) * Q + (exp2 (K * i) * q + r) := by rw [hRqr, hcQR]
      _ = exp2 (K * i) * (exp2 K * exp2 (K * d)) * Q + exp2 (K * i) * q + r := by
        rw [hkt, exp2_add, exp2_add, add_assoc]
      _ = exp2 (K * i) * (q + exp2 K * (exp2 (K * d) * Q)) + r := by ring
  set q' := divM q (exp2 K); set v := seqAt K R i
  have hqv : exp2 K * q' + v = q := mul_divM_add_modM hI0 (exp2_pos K)
  rw [seqAt_def K c i, hdiv]
  refine ((divM_eq_and_modM_eq (q := q' + exp2 (K * d) * Q) (r := v) ?_
    (seqAt_lt hI0 K R i)).2).symm
  calc q + exp2 K * (exp2 (K * d) * Q) = exp2 K * q' + v + exp2 K * (exp2 (K * d) * Q) := by
        rw [hqv]
    _ = exp2 K * (q' + exp2 (K * d) * Q) + v := by ring

/-- Extending a prefix from length $t$ to $t + 1$ appends `seqAt K c t` in digit position $t$. -/
theorem seqPrefix_append {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (K c t : M) :
    seqPrefix K c (t + 1) = seqPrefix K c t + exp2 (K * t) * seqAt K c t := by
  set q := divM c (exp2 (K * t)); set r := seqPrefix K c t
  set q' := divM q (exp2 K); set v := seqAt K c t
  have hcr : exp2 (K * t) * q + r = c := mul_divM_add_modM hI0 (exp2_pos (K * t))
  have hqv : exp2 K * q' + v = q := mul_divM_add_modM hI0 (exp2_pos K)
  refine (divM_eq_and_modM_eq (q := q') ?_
    (seqAt_append hI0 (seqPrefix_lt hI0 K c t) (seqAt_lt hI0 K c t)).1).2
  calc c = exp2 (K * t) * (exp2 K * q' + v) + r := by rw [hqv, hcr]
    _ = exp2 (K * t) * exp2 K * q' + (r + exp2 (K * t) * v) := by ring
    _ = exp2 (K * (t + 1)) * q' + (r + exp2 (K * t) * v) := by rw [← exp2_add, mul_add, mul_one]

/-- Nested prefix truncation: for $s \le t$, truncating a length-$t$ prefix to length $s$ yields
the length-$s$ prefix. -/
theorem seqPrefix_seqPrefix {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {K c t s : M}
    (hst : s ≤ t) : seqPrefix K (seqPrefix K c t) s = seqPrefix K c s := by
  obtain ⟨d, hd⟩ := exists_add_of_le hst
  set Q := divM c (exp2 (K * t)); set R := seqPrefix K c t
  set q := divM R (exp2 (K * s)); set r := seqPrefix K R s
  have h1 : exp2 (K * t) * Q + R = c := mul_divM_add_modM hI0 (exp2_pos (K * t))
  have h2 : exp2 (K * s) * q + r = R := mul_divM_add_modM hI0 (exp2_pos (K * s))
  refine ((divM_eq_and_modM_eq (q := exp2 (K * d) * Q + q) (r := r) ?_
    (seqPrefix_lt hI0 K R s)).2).symm
  calc c = exp2 (K * (s + d)) * Q + (exp2 (K * s) * q + r) := by rw [← hd, h2, h1]
    _ = exp2 (K * s) * exp2 (K * d) * Q + exp2 (K * s) * q + r := by
      rw [mul_add, exp2_add, add_assoc]
    _ = exp2 (K * s) * (exp2 (K * d) * Q + q) + r := by ring
end SeqPrefix

/-- $\Sigma^0_0$ graph formula for `seqPrefix tK tc tt = tr`. -/
def seqPrefixEqFormula {m k : ℕ} (tK tc tt tr : L2Term m) : L2Formula m k :=
  .and (.lt tr (.exp2 (.mul tK tt))) (L2Formula.bdExLe tc
    (.eq tc.lift (.add (.mul (.exp2 (.mul tK.lift tt.lift)) (.var (Fin.last m))) tr.lift)))

/-- Definitional unfolding of `ExpArith.seqPrefixEqFormula`. -/
theorem seqPrefixEqFormula_def {m k : ℕ} (tK tc tt tr : L2Term m) :
    seqPrefixEqFormula (k := k) tK tc tt tr = .and (.lt tr (.exp2 (.mul tK tt)))
      (L2Formula.bdExLe tc (.eq tc.lift
        (.add (.mul (.exp2 (.mul tK.lift tt.lift)) (.var (Fin.last m))) tr.lift))) := rfl

/-- `seqPrefixEqFormula` is $\Sigma^0_0$. -/
theorem isSigma0_seqPrefixEqFormula {m k : ℕ} (tK tc tt tr : L2Term m) :
    (seqPrefixEqFormula (k := k) tK tc tt tr).IsSigma0 := .and (.lt _ _) (.bdExLe _ (.eq _ _))

/-- Semantic characterization of `seqPrefixEqFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_seqPrefixEqFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (tK tc tt tr : L2Term m) (v : Fin m → M)
    (S : Fin k → Set M) :
    (seqPrefixEqFormula tK tc tt tr).Holds v S ↔
      seqPrefix (tK.eval v) (tc.eval v) (tt.eval v) = tr.eval v := by
  simp only [seqPrefixEqFormula_def, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdExLe, L2Formula.holds_eq, L2Term.eval_lift, L2Term.eval_var,
    L2Term.eval_add, L2Term.eval_mul, L2Term.eval_exp2, Fin.snoc_last]
  refine ⟨fun ⟨hr, _, _, hq⟩ ↦ (divM_eq_and_modM_eq hq hr).2, fun heq ↦ ?_⟩
  rw [← heq]
  exact ⟨seqPrefix_lt hI0 _ _ _, divM (tc.eval v) (exp2 (tK.eval v * tt.eval v)),
    divM_le hI0 (exp2_pos _), (mul_divM_add_modM hI0 (exp2_pos _)).symm⟩

/-- **Extensionality of base-$2^K$ sequence codes** in $\mathsf{I}\Sigma^0_0$: two sequence codes
below $2^{K n}$ with identical coordinates on $[0, n)$ are equal. -/
theorem seqAt_ext {M : Type*} [ExpArith M] {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮)
    {K n c₁ c₂ : M} (hc₁ : c₁ < exp2 (K * n)) (hc₂ : c₂ < exp2 (K * n))
    (h : ∀ i < n, seqAt K c₁ i = seqAt K c₂ i) : c₁ = c₂ := by
  let φ : L2Formula 5 0 := .imp (.le (.var 4) (.var 1))
    (L2Formula.bdExLt (.exp2 (.mul (.var 0) (.var 4)))
      (.and (seqPrefixEqFormula (.var 0) (.var 2) (.var 4) (.var 5))
        (seqPrefixEqFormula (.var 0) (.var 3) (.var 4) (.var 5))))
  have hφ : φ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.and (isSigma0_seqPrefixEqFormula _ _ _ _)
      (isSigma0_seqPrefixEqFormula _ _ _ _)))
  let v0 : Fin 4 → M := ![K, n, c₁, c₂]
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ n → seqPrefix K c₁ t = seqPrefix K c₂ t) := fun t ↦ by
    have hv1 : Fin.snoc v0 t = ![K, n, c₁, c₂, t] := by ext j; fin_cases j <;> rfl
    simp only [φ, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
      L2Formula.holds_and, holds_seqPrefixEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2,
      L2Term.eval_mul, hv1]
    exact imp_congr_right fun _ ↦
      ⟨fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm,
       fun heq ↦ ⟨seqPrefix K c₁ t, seqPrefix_lt hI0 _ _ _, rfl, heq.symm⟩⟩
  have hn := (hev n).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j)
    ((hev 0).mpr fun _ ↦ by rw [seqPrefix_zero, seqPrefix_zero])
    (fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
      have htn : t < n := add_one_le_iff.mp ht1
      rw [seqPrefix_append hI0, seqPrefix_append hI0, (hev t).mp ht (le_of_lt htn), h t htn])
    n) le_rfl
  rwa [seqPrefix_eq_self hc₁, seqPrefix_eq_self hc₂] at hn

end ExpArith
end Delta1CABooleanAndPrefix

section PrimitiveRecursion
variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

private theorem exists_seq_reencode_append (hI0 : ModelsISigma 0 M 𝒮) {K c n val K' : M}
    (hK : K ≤ K') (hval : val < ExpArith.exp2 K') :
    ∃ c' < ExpArith.exp2 (K' * (n + 1)),
      ExpArith.seqAt K' c' n = val ∧
      ∀ i < n, ExpArith.seqAt K' c' i = ExpArith.seqAt K c i := by
  let φ : L2Formula 4 0 := ExpArith.seqAtEqFormula (.var 0) (.var 1) (.var 2) (.var 3)
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 K) c
  have hev : ∀ i u : M, φ.Holds (Fin.snoc (Fin.snoc v i) u) Fin.elim0 ↔
      ExpArith.seqAt K c i = u := fun _ _ ↦ by
    simp only [φ, ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var]; rfl
  obtain ⟨c₀, hc₀, hsat⟩ := ExpArith.exists_seq_code_of_isigma0 hI0 φ
    (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) v Fin.elim0 (fun j ↦ Fin.elim0 j) K' n fun i _ ↦
      ⟨ExpArith.seqAt K c i, lt_of_lt_of_le (ExpArith.seqAt_lt hI0 K c i) (ExpArith.exp2_mono hK),
        (hev i _).mpr rfl⟩
  obtain ⟨hc', hnat, hold⟩ := ExpArith.seqAt_append hI0 hc₀ hval
  exact ⟨c₀ + ExpArith.exp2 (K' * n) * val, hc', hnat,
    fun i hi ↦ (hold i hi).trans ((hev i _).mp (hsat i hi)).symm⟩

private def stepGraph (step : M → M → M) : Set M :=
  {p : M | ∃ x : M, p = ExpArith.mPair x (step (ExpArith.mUnpair1 x) (ExpArith.mUnpair2 x))}

private def stepGraphFormula : L2Formula 3 1 :=
  L2Formula.bdExLe
    (.add (.mul (.add (.var 0) (.var 1)) (.add (.add (.var 0) (.var 1)) .one))
      (.mul (.add .one .one) (.var 1)))
    (.and (ExpArith.mPairEqFormula (.var 0) (.var 1) (.var 3))
      (ExpArith.mPairMemFormula 0 (.var 3) (.var 2)))

private theorem isSigma0_stepGraphFormula : stepGraphFormula.IsSigma0 :=
  .bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
    (ExpArith.isSigma0_mPairMemFormula _ _ _))

private theorem holds_stepGraphFormula_iff (hI0 : ModelsISigma 0 M 𝒮) (step : M → M → M)
    (i s s' : M) :
    stepGraphFormula.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i) s) s') ![stepGraph step] ↔
      step i s = s' := by
  have hv1 : Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i) s) s' = ![i, s, s'] := by
    ext j; fin_cases j <;> rfl
  have hv2 : ∀ p : M, Fin.snoc ![i, s, s'] p = ![i, s, s', p] := fun _ ↦ by
    ext j; fin_cases j <;> rfl
  have h1 : (![i, s, s'] : Fin 3 → M) 1 = s := rfl
  have hp1 : ∀ p : M, (![i, s, s', p] : Fin 4 → M) 1 = s := fun _ ↦ rfl
  have hp2 : ∀ p : M, (![i, s, s', p] : Fin 4 → M) 2 = s' := fun _ ↦ rfl
  have hp3 : ∀ p : M, (![i, s, s', p] : Fin 4 → M) 3 = p := fun _ ↦ rfl
  simp only [hv1, stepGraphFormula, L2Formula.holds_bdExLe, L2Formula.holds_and,
    ExpArith.holds_mPairEqFormula_iff hI0, ExpArith.holds_mPairMemFormula_iff hI0,
    L2Term.eval_var, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, one_add_one_eq_two, hv2,
    Matrix.cons_val_zero, h1, hp1, hp2, hp3]
  constructor
  · rintro ⟨p, _, rfl, x, hx⟩
    obtain ⟨rfl, hs'⟩ := ExpArith.mPair_injective hI0 hx
    rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hs'; exact hs'.symm
  · rintro rfl
    refine ⟨ExpArith.mPair i s, ?_, rfl, ExpArith.mPair i s,
      by rw [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]⟩
    rw [(ExpArith.mPair_eq_iff hI0).mp rfl]
    calc ExpArith.mPair i s = 1 * ExpArith.mPair i s := (one_mul _).symm
      _ ≤ 2 * ExpArith.mPair i s := mul_le_mul_of_nonneg_right
        (show (1 : M) ≤ 2 by rw [← one_add_one_eq_two]; exact le_self_add) zero_le

private def traceBodyFormula {m k : ℕ} (step : L2Formula (m + 3) k) : L2Formula (m + 4) k :=
  let vK : L2Term (m + 4) := .var (Fin.last (m + 2)).castSucc
  let vc : L2Term (m + 4) := .var (Fin.last (m + 3))
  let vt : L2Term (m + 4) := .var (Fin.last (m + 1)).castSucc.castSucc
  let vinit : L2Term (m + 4) := .var (Fin.last m).castSucc.castSucc.castSucc
  let ρ : Fin (m + 3) → Fin (m + 7) := Fin.snoc (Fin.snoc (Fin.snoc
    (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
    (Fin.last (m + 4)).castSucc.castSucc) (Fin.last (m + 5)).castSucc) (Fin.last (m + 6))
  .and (.lt vc (.exp2 (.mul vK (.add vt .one))))
    (.and (ExpArith.seqAtEqFormula vK vc .zero vinit)
      (L2Formula.bdAllLt vt (L2Formula.bdExLt (.exp2 vK.lift) (L2Formula.bdExLt (.exp2 vK.lift.lift)
        (.and (ExpArith.seqAtEqFormula vK.lift.lift.lift vc.lift.lift.lift
            (.var (Fin.last (m + 4)).castSucc.castSucc) (.var (Fin.last (m + 5)).castSucc))
          (.and (ExpArith.seqAtEqFormula vK.lift.lift.lift vc.lift.lift.lift
              (.add (.var (Fin.last (m + 4)).castSucc.castSucc) .one) (.var (Fin.last (m + 6))))
            (step.renameVars ρ)))))))

private theorem isSigma0_traceBodyFormula {m k : ℕ} {step : L2Formula (m + 3) k}
    (hstep : step.IsSigma0) : (traceBodyFormula step).IsSigma0 :=
  .and (.lt _ _) (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
    (.bdAllLt _ (.bdExLt _ (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
      (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (hstep.renameVars _)))))))

private theorem holds_traceBodyFormula_iff (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (step : L2Formula (m + 3) k) (v : Fin m → M) (S : Fin k → Set M) (init t K c : M) :
    (traceBodyFormula step).Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v init) t) K) c) S ↔
      c < ExpArith.exp2 (K * (t + 1)) ∧ ExpArith.seqAt K c 0 = init ∧
      ∀ i < t, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) (ExpArith.seqAt K c i))
        (ExpArith.seqAt K c (i + 1))) S := by
  simp only [traceBodyFormula, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_bdAllLt,
    L2Formula.holds_bdExLt, ExpArith.holds_seqAtEqFormula_iff hI0, L2Formula.holds_renameVars,
    L2Term.eval_lift, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add,
    L2Term.eval_one, L2Term.eval_zero, Fin.snoc_last, Fin.snoc_castSucc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  have hvec : ∀ u u' : M,
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v init) t) K) c)
        i) u) u' ∘ Fin.snoc (Fin.snoc (Fin.snoc
        (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (m + 4)).castSucc.castSucc) (Fin.last (m + 5)).castSucc) (Fin.last (m + 6))) =
      Fin.snoc (Fin.snoc (Fin.snoc v i) u) u' := fun _ _ ↦ by
    ext j; cases j using Fin.lastCases with | last => simp | cast j =>
      cases j using Fin.lastCases with | last => simp | cast j =>
        cases j using Fin.lastCases <;> simp
  exact ⟨fun ⟨u, _, u', _, hu, hu', hst⟩ ↦ by rw [hvec] at hst; rwa [hu, hu'],
    fun hst ↦ ⟨ExpArith.seqAt K c i, ExpArith.seqAt_lt hI0 _ _ _,
      ExpArith.seqAt K c (i + 1), ExpArith.seqAt_lt hI0 _ _ _, rfl, rfl, by rwa [hvec]⟩⟩

private theorem trace_extend {m k : ℕ} {step : L2Formula (m + 3) k} {v : Fin m → M}
    {S : Fin k → Set M} {K K' c c' init t s' : M} (h0 : ExpArith.seqAt K c 0 = init)
    (hprev : ∀ i < t, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) (ExpArith.seqAt K c i))
      (ExpArith.seqAt K c (i + 1))) S)
    (hstep_t : step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v t) (ExpArith.seqAt K c t)) s') S)
    (hnat : ExpArith.seqAt K' c' (t + 1) = s')
    (hold : ∀ i < t + 1, ExpArith.seqAt K' c' i = ExpArith.seqAt K c i) :
    ExpArith.seqAt K' c' 0 = init ∧
    ∀ i < t + 1, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) (ExpArith.seqAt K' c' i))
      (ExpArith.seqAt K' c' (i + 1))) S := by
  refine ⟨by rw [hold 0 (lt_of_le_of_lt zero_le (ExpArith.lt_add_one t)), h0], fun i hi ↦ ?_⟩
  rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hilt | rfl
  · rw [hold i (lt_trans hilt (ExpArith.lt_add_one t)),
      hold (i + 1) (ExpArith.lt_add_one_iff.mpr (ExpArith.add_one_le_iff.mpr hilt))]
    exact hprev i hilt
  · rw [hold i (ExpArith.lt_add_one i), hnat]; exact hstep_t

/-- **Bounded primitive recursion in $\mathsf{I}\Sigma^0_0$**: for any $\Sigma^0_0$ step relation
total within $[0, 2^K)$ up to $N$, there exists a base-$2^K$ sequence trace $c < 2^{K (N + 1)}$
starting at `init` and realizing the step relation at every $i < N$. -/
theorem ModelsISigma.exists_bounded_primRec (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (step : L2Formula (m + 3) k) (hstep : step.IsSigma0)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮)
    (K init N : M) (hinit : init < ExpArith.exp2 K)
    (htot : ∀ i < N, ∀ s < ExpArith.exp2 K,
      ∃ s' < ExpArith.exp2 K, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) s) s') S) :
    ∃ c < ExpArith.exp2 (K * (N + 1)), ExpArith.seqAt K c 0 = init ∧
      ∀ i < N, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) (ExpArith.seqAt K c i))
        (ExpArith.seqAt K c (i + 1))) S := by
  let ρ : Fin (m + 4) → Fin (m + 5) := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
    (Fin.last (m + 1)).castSucc.castSucc.castSucc) (Fin.last (m + 3)).castSucc)
    (Fin.last m).castSucc.castSucc.castSucc.castSucc) (Fin.last (m + 4))
  let ψ : L2Formula (m + 4) k :=
    .imp (.le (.var (Fin.last (m + 3))) (.var (Fin.last (m + 2)).castSucc))
      (L2Formula.bdExLt (.exp2 (.mul (.var (Fin.last m).castSucc.castSucc.castSucc)
        (.add (.var (Fin.last (m + 3))) .one))) ((traceBodyFormula step).renameVars ρ))
  have hψ : ψ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ ((isSigma0_traceBodyFormula hstep).renameVars ρ))
  let v0 : Fin (m + 3) → M := Fin.snoc (Fin.snoc (Fin.snoc v K) init) N
  have hev : ∀ t : M, ψ.Holds (Fin.snoc v0 t) S ↔
      (t ≤ N → ∃ c < ExpArith.exp2 (K * (t + 1)), ExpArith.seqAt K c 0 = init ∧
        ∀ i < t, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) (ExpArith.seqAt K c i))
          (ExpArith.seqAt K c (i + 1))) S) := fun t ↦ by
    simp only [ψ, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
      L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
      L2Term.eval_add, L2Term.eval_one, v0, Fin.snoc_last, Fin.snoc_castSucc]
    have hvec : ∀ c : M, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v K) init) N) t) c ∘ ρ) =
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v init) t) K) c := fun _ ↦ by
      ext j; cases j using Fin.lastCases with | last => simp [ρ] | cast j =>
        cases j using Fin.lastCases with | last => simp [ρ] | cast j =>
          cases j using Fin.lastCases with | last => simp [ρ] | cast j =>
            cases j using Fin.lastCases <;> simp [ρ]
    refine imp_congr_right fun _ ↦ exists_congr fun c ↦ ?_
    rw [hvec, holds_traceBodyFormula_iff hI0]
    exact ⟨fun ⟨hc, _, h0, hst⟩ ↦ ⟨hc, h0, hst⟩, fun ⟨hc, h0, hst⟩ ↦ ⟨hc, hc, h0, hst⟩⟩
  have hbase : ψ.Holds (Fin.snoc v0 0) S := (hev 0).mpr fun _ ↦ by
    obtain ⟨hc, h0, _⟩ := ExpArith.seqAt_append hI0 (k := K) (n := 0) (code := 0)
      (by rw [mul_zero, ExpArith.exp2_zero]; exact zero_lt_one) hinit
    rw [mul_zero, ExpArith.exp2_zero, one_mul, zero_add] at hc h0
    exact ⟨init, hc, h0, fun i hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hst : ∀ t : M, ψ.Holds (Fin.snoc v0 t) S → ψ.Holds (Fin.snoc v0 (t + 1)) S :=
    fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
      have htn : t < N := ExpArith.add_one_le_iff.mp ht1
      obtain ⟨c, hc, h0, hprev⟩ := (hev t).mp ht (le_of_lt htn)
      obtain ⟨s', hs', hstep_t⟩ := htot t htn (ExpArith.seqAt K c t) (ExpArith.seqAt_lt hI0 K c t)
      obtain ⟨hc', hnat, hold⟩ := ExpArith.seqAt_append hI0 hc hs'
      exact ⟨c + ExpArith.exp2 (K * (t + 1)) * s', hc', trace_extend h0 hprev hstep_t hnat hold⟩
  exact (hev N).mp (hI0 ψ hψ v0 S hS hbase hst N) le_rfl

/-- **Bounded primitive recursion in $\mathsf{RCA}_0^*$ (finite trace form)**: any coded step
function bounded by $2^K$ on $[0, N)$ admits a base-$2^K$ sequence trace of length $N + 1$. -/
theorem ModelsRCA0Star.exists_bounded_primRec (hRCA : ModelsRCA0Star M 𝒮) (step : M → M → M)
    (hstep : IsCodedFun M 𝒮 (fun p ↦ step (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p)))
    (K init N : M) (hinit : init < ExpArith.exp2 K)
    (hbound : ∀ i < N, ∀ s < ExpArith.exp2 K, step i s < ExpArith.exp2 K) :
    ∃ c < ExpArith.exp2 (K * (N + 1)), ExpArith.seqAt K c 0 = init ∧
      ∀ i < N, ExpArith.seqAt K c (i + 1) = step i (ExpArith.seqAt K c i) := by
  obtain ⟨c, hc, h0, htr⟩ := ModelsISigma.exists_bounded_primRec hRCA.1 stepGraphFormula
    isSigma0_stepGraphFormula Fin.elim0 ![stepGraph step] (fun j ↦ by fin_cases j; exact hstep)
    K init N hinit (fun i hi s hs ↦ ⟨step i s, hbound i hi s hs,
      (holds_stepGraphFormula_iff hRCA.1 step i s (step i s)).mpr rfl⟩)
  exact ⟨c, hc, h0, fun i hi ↦ ((holds_stepGraphFormula_iff hRCA.1 step _ _ _).mp (htr i hi)).symm⟩

/-- **Unbounded primitive recursion in $\mathsf{I}\Sigma^0_1$**: for any $\Sigma^0_0$ total step
relation on $[0, N)$, there exist a bit-width $K$ and a base-$2^K$ sequence trace
$c < 2^{K (N + 1)}$ starting at `init` and realizing the step relation at every $i < N$. -/
theorem ModelsISigma.exists_primRec_trace (hI0 : ModelsISigma 0 M 𝒮) (hI1 : ModelsISigma 1 M 𝒮)
    {m k : ℕ} (step : L2Formula (m + 3) k) (hstep : step.IsSigma0)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (init N : M)
    (htot : ∀ i < N, ∀ s : M, ∃ s' : M, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) s) s') S) :
    ∃ K c : M, c < ExpArith.exp2 (K * (N + 1)) ∧ ExpArith.seqAt K c 0 = init ∧
      ∀ i < N, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) (ExpArith.seqAt K c i))
        (ExpArith.seqAt K c (i + 1))) S := by
  let ρ : Fin (m + 4) → Fin (m + 5) := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
    (Fin.last m).castSucc.castSucc.castSucc.castSucc) (Fin.last (m + 2)).castSucc.castSucc)
    (Fin.last (m + 3)).castSucc) (Fin.last (m + 4))
  let P : L2Formula (m + 3) k := (L2Formula.imp (.le (.var (Fin.last (m + 2)).castSucc.castSucc)
      (.var (Fin.last (m + 1)).castSucc.castSucc.castSucc))
    ((traceBodyFormula step).renameVars ρ)).ex.ex
  have hP : P.IsSigma 1 :=
    .ex (.ex_isSigma0 (.imp (.le _ _) ((isSigma0_traceBodyFormula hstep).renameVars ρ)))
  let v0 : Fin (m + 2) → M := Fin.snoc (Fin.snoc v init) N
  have hev : ∀ t : M, P.Holds (Fin.snoc v0 t) S ↔
      ∃ K c : M, t ≤ N → c < ExpArith.exp2 (K * (t + 1)) ∧ ExpArith.seqAt K c 0 = init ∧
        ∀ i < t, step.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) (ExpArith.seqAt K c i))
          (ExpArith.seqAt K c (i + 1))) S := fun t ↦ by
    simp only [P, L2Formula.holds_ex, L2Formula.holds_imp, L2Formula.holds_le,
      L2Formula.holds_renameVars, L2Term.eval_var, v0, Fin.snoc_last, Fin.snoc_castSucc]
    have hvec : ∀ K c : M,
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v init) N) t) K) c ∘ ρ) =
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v init) t) K) c := fun _ _ ↦ by
      ext j; cases j using Fin.lastCases with | last => simp [ρ] | cast j =>
        cases j using Fin.lastCases with | last => simp [ρ] | cast j =>
          cases j using Fin.lastCases with | last => simp [ρ] | cast j =>
            cases j using Fin.lastCases <;> simp [ρ]
    exact exists_congr fun K ↦ exists_congr fun c ↦ imp_congr_right fun _ ↦ by
      rw [hvec, holds_traceBodyFormula_iff hI0]
  have hbase : P.Holds (Fin.snoc v0 0) S := (hev 0).mpr <| by
    obtain ⟨hc, h0, _⟩ := ExpArith.seqAt_append hI0 (k := init) (n := 0) (code := 0)
      (by rw [mul_zero, ExpArith.exp2_zero]; exact zero_lt_one) (ExpArith.lt_exp2 init)
    rw [mul_zero, ExpArith.exp2_zero, one_mul, zero_add] at hc h0
    exact ⟨init, init, fun _ ↦ ⟨hc, h0, fun i hi ↦ absurd hi (not_lt_of_ge zero_le)⟩⟩
  have hst : ∀ t : M, P.Holds (Fin.snoc v0 t) S → P.Holds (Fin.snoc v0 (t + 1)) S :=
    fun t ht ↦ (hev (t + 1)).mpr <| by
      by_cases ht1 : t + 1 ≤ N
      · have htn : t < N := ExpArith.add_one_le_iff.mp ht1
        obtain ⟨K, c, hKc⟩ := (hev t).mp ht; obtain ⟨_, h0, hprev⟩ := hKc (le_of_lt htn)
        obtain ⟨s', hstep_t⟩ := htot t htn (ExpArith.seqAt K c t)
        obtain ⟨c', hc', hnat, hold⟩ := exists_seq_reencode_append hI0 (K := K) (c := c)
          (n := t + 1) (K' := K + s' + 1) (le_trans le_self_add le_self_add)
          (lt_of_le_of_lt (le_trans le_add_self le_self_add) (ExpArith.lt_exp2 _))
        exact ⟨K + s' + 1, c', fun _ ↦ ⟨hc', trace_extend h0 hprev hstep_t hnat hold⟩⟩
      · exact ⟨0, 0, fun h ↦ absurd h ht1⟩
  obtain ⟨K, c, hKc⟩ := (hev N).mp (hI1 P hP v0 S hS hbase hst N)
  exact ⟨K, c, hKc le_rfl⟩

/-- **Unbounded primitive recursion in $\mathsf{RCA}_0$ (finite trace form)**: any coded step
function admits a base-$2^K$ sequence trace of length $N + 1$ for every $N \in M$. -/
theorem ModelsRCA0.exists_primRec_trace (hRCA : ModelsRCA0 M 𝒮) (step : M → M → M)
    (hstep : IsCodedFun M 𝒮 (fun p ↦ step (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p)))
    (init N : M) :
    ∃ K c : M, c < ExpArith.exp2 (K * (N + 1)) ∧ ExpArith.seqAt K c 0 = init ∧
      ∀ i < N, ExpArith.seqAt K c (i + 1) = step i (ExpArith.seqAt K c i) := by
  obtain ⟨K, c, hc, h0, htr⟩ := ModelsISigma.exists_primRec_trace hRCA.1.1 hRCA.2 stepGraphFormula
    isSigma0_stepGraphFormula Fin.elim0 ![stepGraph step] (fun j ↦ by fin_cases j; exact hstep)
    init N (fun i _ s ↦ ⟨step i s,
      (holds_stepGraphFormula_iff hRCA.1.1 step i s (step i s)).mpr rfl⟩)
  exact ⟨K, c, hc, h0,
    fun i hi ↦ ((holds_stepGraphFormula_iff hRCA.1.1 step _ _ _).mp (htr i hi)).symm⟩

end PrimitiveRecursion

section OmegaModelBridges

private def natPairEqFormula {m k : ℕ} (ta tb tp : L2Term m) : L2Formula m k :=
  (L2Formula.and (.lt ta tb) (.eq tp (.add (.mul tb tb) ta))).or
    (.and (.le tb ta) (.eq tp (.add (.add (.mul ta ta) ta) tb)))

private theorem isSigma0_natPairEqFormula {m k : ℕ} (ta tb tp : L2Term m) :
    (natPairEqFormula (k := k) ta tb tp).IsSigma0 :=
  .or (.and (.lt _ _) (.eq _ _)) (.and (.le _ _) (.eq _ _))

private theorem holds_natPairEqFormula_iff {m k : ℕ} (ta tb tp : L2Term m) (v : Fin m → ℕ)
    (S : Fin k → Set ℕ) :
    (natPairEqFormula ta tb tp).Holds v S ↔ Nat.pair (ta.eval v) (tb.eval v) = tp.eval v := by
  simp only [natPairEqFormula, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_le, L2Formula.holds_eq, L2Term.eval_add, L2Term.eval_mul, Nat.pair]
  split_ifs with h
  · exact ⟨fun h' ↦ h'.elim (fun h1 ↦ h1.2.symm) (fun h2 ↦ absurd h (not_lt_of_ge h2.1)),
      fun heq ↦ Or.inl ⟨h, heq.symm⟩⟩
  · exact ⟨fun h' ↦ h'.elim (fun h1 ↦ absurd h1.1 h) (fun h2 ↦ h2.2.symm),
      fun heq ↦ Or.inr ⟨not_lt.mp h, heq.symm⟩⟩

private theorem exists_bound_forall_lt {n : ℕ} {P : ℕ → ℕ → Prop}
    (h : ∀ k < n, ∃ w : ℕ, P k w) (hmono : ∀ k w₁ w₂, w₁ ≤ w₂ → P k w₁ → P k w₂) :
    ∃ W : ℕ, ∀ k < n, P k W := by
  induction n with
  | zero => exact ⟨0, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨W₁, hW₁⟩ := ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
    obtain ⟨W₂, hW₂⟩ := h n (Nat.lt_succ_self n)
    refine ⟨max W₁ W₂, fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun hlt ↦ hmono k W₁ _ (le_max_left _ _) (hW₁ k hlt))
      (fun hkn ↦ hkn ▸ hmono n W₂ _ (le_max_right _ _) hW₂)⟩

private theorem exists_seqAt_of_list (σ : List ℕ) :
    ∃ K s : ℕ, s < 2 ^ (K * σ.length) ∧ ∀ k < σ.length, ExpArith.seqAt K s k = σ.getD k 0 := by
  obtain ⟨M, hM⟩ := exists_bound_forall_lt (n := σ.length) (P := fun k M ↦ σ.getD k 0 ≤ M)
    (fun k _ ↦ ⟨σ.getD k 0, le_rfl⟩) (fun _ _ _ hle h ↦ le_trans h hle)
  suffices ∀ n ≤ σ.length, ∃ s < 2 ^ (M * n), ∀ k < n, ExpArith.seqAt M s k = σ.getD k 0 by
    obtain ⟨s, hs, hget⟩ := this σ.length le_rfl; exact ⟨M, s, hs, hget⟩
  intro n hn; induction n with
  | zero => exact ⟨0, by simp, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨s, hs, hprev⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨hs', hnat, hold⟩ := ExpArith.seqAt_append (modelsISigma_nat 0 ∅) hs
      (lt_of_le_of_lt (hM n (Nat.lt_of_succ_le hn)) Nat.lt_two_pow_self)
    exact ⟨s + 2 ^ (M * n) * σ.getD n 0, hs', fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
      (fun hlt ↦ (hold k hlt).trans (hprev k hlt)) (fun hkn ↦ hkn ▸ hnat)⟩

private abbrev bdEx₂ {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 2) k) : L2Formula m k :=
  L2Formula.bdExLe b (L2Formula.bdExLe b.lift φ)

private abbrev bdEx₃ {m k : ℕ} (b : L2Term m) (φ : L2Formula (m + 3) k) : L2Formula m k :=
  L2Formula.bdExLe b (bdEx₂ b.lift φ)

private theorem isSigma0_bdEx₂ {m k : ℕ} {b : L2Term m} {φ : L2Formula (m + 2) k}
    (h : φ.IsSigma0) : (bdEx₂ b φ).IsSigma0 := .bdExLe _ (.bdExLe _ h)

private theorem isSigma0_bdEx₃ {m k : ℕ} {b : L2Term m} {φ : L2Formula (m + 3) k}
    (h : φ.IsSigma0) : (bdEx₃ b φ).IsSigma0 := .bdExLe _ (isSigma0_bdEx₂ h)

private theorem exists_sigma0_eval_code (c : Code) :
    ∃ θ : L2Formula 3 1, θ.IsSigma0 ∧
      ∀ (B : Set ℕ) (x y : ℕ),
        y ∈ Code.eval B.oracle c x ↔ ∃ w : ℕ, θ.Holds ![x, y, w] ![B] := by
  induction c with
  | zero => exact ⟨.eq (.var 1) .zero, .eq _ _, fun _ _ _ ↦ by simp [Code.eval_zero]⟩
  | succ => exact ⟨.eq (.var 1) (.add (.var 0) .one), .eq _ _, fun _ _ _ ↦ by simp [Code.eval_succ]⟩
  | left =>
    refine ⟨L2Formula.bdExLe (.var 0) (natPairEqFormula (.var 1) (.var 3) (.var 0)),
      .bdExLe _ (isSigma0_natPairEqFormula _ _ _), fun _ x y ↦ ?_⟩
    simp only [L2Formula.holds_bdExLe, holds_natPairEqFormula_iff, L2Term.eval_var, Code.eval_left,
      Part.mem_some_iff, Matrix.cons_val_zero]
    exact ⟨fun h ↦ ⟨0, x.unpair.2, Nat.unpair_right_le x, h ▸ Nat.pair_unpair x⟩,
      fun ⟨_, z, _, hz⟩ ↦ by rw [← show Nat.pair y z = x from hz]; simp [Nat.unpair_pair]⟩
  | right =>
    refine ⟨L2Formula.bdExLe (.var 0) (natPairEqFormula (.var 3) (.var 1) (.var 0)),
      .bdExLe _ (isSigma0_natPairEqFormula _ _ _), fun _ x y ↦ ?_⟩
    simp only [L2Formula.holds_bdExLe, holds_natPairEqFormula_iff, L2Term.eval_var, Code.eval_right,
      Part.mem_some_iff, Matrix.cons_val_zero]
    exact ⟨fun h ↦ ⟨0, x.unpair.1, Nat.unpair_left_le x, h ▸ Nat.pair_unpair x⟩,
      fun ⟨_, a, _, ha⟩ ↦ by rw [← show Nat.pair a y = x from ha]; simp [Nat.unpair_pair]⟩
  | oracle =>
    refine ⟨(L2Formula.and (.mem 0 (.var 0)) (.eq (.var 1) .one)).or
        (.and (.not (.mem 0 (.var 0))) (.eq (.var 1) .zero)),
      .or (.and (.mem _ _) (.eq _ _)) (.and (.not (.mem _ _)) (.eq _ _)), fun B x y ↦ ?_⟩
    simp only [L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_mem, L2Formula.holds_not,
      L2Formula.holds_eq, L2Term.eval_var, L2Term.eval_one, L2Term.eval_zero, Code.eval_oracle,
      Set.oracle_apply, Part.mem_some_iff, Matrix.cons_val_zero, Matrix.cons_val_one, exists_const]
    by_cases hx : x ∈ B <;> simp [hx]
  | pair c₁ c₂ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁, h₁⟩ := ih₁; obtain ⟨θ₂, hθ₂, h₂⟩ := ih₂
    let θ : L2Formula 3 1 := bdEx₂ (.var 2) (bdEx₂ (L2Term.var 2).lift.lift
      (.and (natPairEqFormula (.var 3) (.var 4) (.var 1))
        (.and (θ₁.renameVars ![0, 3, 5]) (θ₂.renameVars ![0, 4, 6]))))
    refine ⟨θ, isSigma0_bdEx₂ (isSigma0_bdEx₂ (.and (isSigma0_natPairEqFormula _ _ _)
      (.and (hθ₁.renameVars _) (hθ₂.renameVars _)))), fun B x y ↦ ?_⟩
    rw [Code.mem_eval_pair]
    have hw2 : ∀ w : ℕ, (![x, y, w] : Fin 3 → ℕ) 2 = w := fun _ ↦ rfl
    simp only [θ, bdEx₂, L2Formula.holds_bdExLe, L2Formula.holds_and, holds_natPairEqFormula_iff,
      L2Formula.holds_renameVars, L2Term.eval_lift, L2Term.eval_var, hw2]
    have hv : ∀ w y₁ y₂ w₁ w₂ : ℕ,
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y, w] y₁) y₂) w₁) w₂ ∘ ![0, 3, 5]) =
          ![x, y₁, w₁] ∧
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y, w] y₁) y₂) w₁) w₂ ∘ ![0, 4, 6]) =
          ![x, y₂, w₂] :=
      fun _ _ _ _ _ ↦ ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩
    refine ⟨fun ⟨y₁, hy₁, y₂, hy₂, hpair⟩ ↦ ?_,
      fun ⟨w, y₁, _, y₂, _, w₁, _, w₂, _, hpair, hw₁, hw₂⟩ ↦ ?_⟩
    · obtain ⟨w₁, hw₁⟩ := (h₁ B x y₁).mp hy₁; obtain ⟨w₂, hw₂⟩ := (h₂ B x y₂).mp hy₂
      exact ⟨y₁ + y₂ + w₁ + w₂, y₁, by omega, y₂, by omega, w₁, by omega, w₂, by omega,
        hpair, by rwa [(hv _ _ _ _ _).1], by rwa [(hv _ _ _ _ _).2]⟩
    · rw [(hv w y₁ y₂ w₁ w₂).1] at hw₁; rw [(hv w y₁ y₂ w₁ w₂).2] at hw₂
      exact ⟨y₁, (h₁ B x y₁).mpr ⟨w₁, hw₁⟩, y₂, (h₂ B x y₂).mpr ⟨w₂, hw₂⟩, hpair⟩
  | comp c₁ c₂ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁, h₁⟩ := ih₁; obtain ⟨θ₂, hθ₂, h₂⟩ := ih₂
    let θ : L2Formula 3 1 := bdEx₃ (.var 2)
      (.and (θ₂.renameVars ![0, 3, 4]) (θ₁.renameVars ![3, 1, 5]))
    refine ⟨θ, isSigma0_bdEx₃ (.and (hθ₂.renameVars _) (hθ₁.renameVars _)), fun B x y ↦ ?_⟩
    rw [Code.eval_comp]; refine Part.mem_bind_iff.trans ?_
    have hw2 : ∀ w : ℕ, (![x, y, w] : Fin 3 → ℕ) 2 = w := fun _ ↦ rfl
    simp only [θ, bdEx₃, bdEx₂, L2Formula.holds_bdExLe, L2Formula.holds_and,
      L2Formula.holds_renameVars, L2Term.eval_lift, L2Term.eval_var, hw2]
    have hv : ∀ w z w₂ w₁ : ℕ,
        (Fin.snoc (Fin.snoc (Fin.snoc ![x, y, w] z) w₂) w₁ ∘ ![0, 3, 4]) = ![x, z, w₂] ∧
        (Fin.snoc (Fin.snoc (Fin.snoc ![x, y, w] z) w₂) w₁ ∘ ![3, 1, 5]) = ![z, y, w₁] :=
      fun _ _ _ _ ↦ ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩
    refine ⟨fun ⟨z, hz, hy⟩ ↦ ?_, fun ⟨w, z, _, w₂, _, w₁, _, hw₂, hw₁⟩ ↦ ?_⟩
    · obtain ⟨w₂, hw₂⟩ := (h₂ B x z).mp hz; obtain ⟨w₁, hw₁⟩ := (h₁ B z y).mp hy
      exact ⟨z + w₂ + w₁, z, by omega, w₂, by omega, w₁, by omega,
        by rwa [(hv _ _ _ _).1], by rwa [(hv _ _ _ _).2]⟩
    · rw [(hv w z w₂ w₁).1] at hw₂; rw [(hv w z w₂ w₁).2] at hw₁
      exact ⟨z, (h₂ B x z).mpr ⟨w₂, hw₂⟩, (h₁ B z y).mpr ⟨w₁, hw₁⟩⟩
  | prec c₁ c₂ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁, h₁⟩ := ih₁; obtain ⟨θ₂, hθ₂, h₂⟩ := ih₂
    let tw5 : L2Term 5 := (L2Term.var 2).lift.lift
    let θ : L2Formula 3 1 := bdEx₂ (.var 0) (.and (natPairEqFormula (.var 3) (.var 4) (.var 0))
      (bdEx₃ tw5 (.and (ExpArith.seqAtEqFormula (.var 5) (.var 6) (.var 4) (.var 1))
        (.and (L2Formula.bdExLe tw5.lift.lift.lift (.and
            (ExpArith.seqAtEqFormula (.var 5) (.var 6) .zero (.var 8)) (θ₁.renameVars ![3, 8, 7])))
          (L2Formula.bdAllLt (.var 4) (bdEx₃ tw5.lift.lift.lift.lift
            (bdEx₂ tw5.lift.lift.lift.lift.lift.lift.lift
              (.and (ExpArith.seqAtEqFormula (.var 5) (.var 6) (.var 8) (.var 9))
                (.and (ExpArith.seqAtEqFormula (.var 5) (.var 6) (.add (.var 8) .one) (.var 10))
                  (.and (natPairEqFormula (.var 8) (.var 9) (.var 12))
                    (.and (natPairEqFormula (.var 3) (.var 12) (.var 13))
                      (θ₂.renameVars ![13, 10, 11]))))))))))))
    refine ⟨θ, isSigma0_bdEx₂ (.and (isSigma0_natPairEqFormula _ _ _)
      (isSigma0_bdEx₃ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
        (.and (.bdExLe _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (hθ₁.renameVars _)))
          (.bdAllLt _ (isSigma0_bdEx₃ (isSigma0_bdEx₂
            (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
              (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
                (.and (isSigma0_natPairEqFormula _ _ _)
                  (.and (isSigma0_natPairEqFormula _ _ _) (hθ₂.renameVars _)))))))))))),
      fun B x y ↦ ?_⟩
    rw [mem_eval_prec_iff_exists_list]
    have hw2 : ∀ w : ℕ, (![x, y, w] : Fin 3 → ℕ) 2 = w := fun _ ↦ rfl
    simp only [θ, tw5, bdEx₃, bdEx₂, L2Formula.holds_bdExLe, L2Formula.holds_bdAllLt,
      L2Formula.holds_and, holds_natPairEqFormula_iff,
      ExpArith.holds_seqAtEqFormula_iff (modelsISigma_nat 0 ∅), L2Formula.holds_renameVars,
      L2Term.eval_lift, L2Term.eval_var, L2Term.eval_zero, L2Term.eval_add, L2Term.eval_one,
      Matrix.cons_val_zero, hw2]
    have hv₀ : ∀ w a n K s w₀ v₀ : ℕ,
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y, w] a) n) K) s) w₀) v₀ ∘
          ![3, 8, 7]) = ![a, v₀, w₀] := fun _ _ _ _ _ _ _ ↦ by ext i; fin_cases i <;> rfl
    have hv₂ : ∀ w a n K s w₀ k v v' w' q₁ q₂ : ℕ,
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc ![x, y, w] a) n) K) s) w₀) k) v) v') w') q₁) q₂ ∘ ![13, 10, 11]) =
          ![q₂, v', w'] := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ext i; fin_cases i <;> rfl
    constructor
    · rintro ⟨σ, hlen, h0, hstep, hn⟩
      obtain ⟨K, s, _, hget⟩ := exists_seqAt_of_list σ
      have hget' : ∀ k ≤ x.unpair.2, ExpArith.seqAt K s k = σ.getD k 0 :=
        fun k hk ↦ hget k (by omega)
      obtain ⟨w₀, hw₀⟩ := (h₁ B x.unpair.1 (σ.getD 0 0)).mp h0
      obtain ⟨W, hW⟩ := exists_bound_forall_lt (n := x.unpair.2)
        (P := fun k W ↦ ∃ v ≤ W, ∃ v' ≤ W, ∃ w' ≤ W, ∃ q₁ ≤ W, ∃ q₂ ≤ W,
          ExpArith.seqAt K s k = v ∧ ExpArith.seqAt K s (k + 1) = v' ∧
          Nat.pair k v = q₁ ∧ Nat.pair x.unpair.1 q₁ = q₂ ∧ θ₂.Holds ![q₂, v', w'] ![B])
        (fun k hk ↦ by
          obtain ⟨w', hw'⟩ := (h₂ B _ _).mp (hstep k hk)
          exact ⟨σ.getD k 0 + σ.getD (k + 1) 0 + w' + Nat.pair k (σ.getD k 0) +
              Nat.pair x.unpair.1 (Nat.pair k (σ.getD k 0)),
            _, by omega, _, by omega, w', by omega, _, by omega, _, by omega,
            hget' k (by omega), hget' (k + 1) (by omega), rfl, rfl, hw'⟩)
        (fun _ _ _ hle ⟨v, hv, v', hv', w', hw', q₁, hq₁, q₂, hq₂, rest⟩ ↦
          ⟨v, hv.trans hle, v', hv'.trans hle, w', hw'.trans hle, q₁, hq₁.trans hle,
            q₂, hq₂.trans hle, rest⟩)
      refine ⟨K + s + w₀ + σ.getD 0 0 + W, x.unpair.1, Nat.unpair_left_le x, x.unpair.2,
        Nat.unpair_right_le x, Nat.pair_unpair x, K, by omega, s, by omega, w₀, by omega,
        (hget' _ le_rfl).trans hn,
        ⟨σ.getD 0 0, by omega, hget' 0 (Nat.zero_le _), by rwa [hv₀]⟩, fun k hk ↦ ?_⟩
      obtain ⟨v, hv, v', hv', w', hw', q₁, hq₁, q₂, hq₂, r⟩ := hW k hk
      exact ⟨v, by omega, v', by omega, w', by omega, q₁, by omega, q₂, by omega,
        r.1, r.2.1, r.2.2.1, r.2.2.2.1, by rw [hv₂]; exact r.2.2.2.2⟩
    · rintro ⟨_, a, _, n, _, hpair, K, _, s, _, w₀, _, hyn, ⟨v₀, _, hv0, hw0⟩, hstep⟩
      have ⟨ha, hn'⟩ : x.unpair.1 = a ∧ x.unpair.2 = n := by
        rw [← show Nat.pair a n = x from hpair]; simp [Nat.unpair_pair]
      rw [hv₀] at hw0; rw [ha, hn']
      have hgetL : ∀ k < n + 1, ((List.range (n + 1)).map (ExpArith.seqAt K s)).getD k 0 =
          ExpArith.seqAt K s k := fun k hk ↦ by simp [List.getD_eq_getElem?_getD, hk]
      refine ⟨(List.range (n + 1)).map (ExpArith.seqAt K s), by simp,
        by rw [hgetL 0 (by omega), show ExpArith.seqAt K s 0 = v₀ from hv0, h₁]; exact ⟨w₀, hw0⟩,
        fun k hk ↦ ?_, by rw [hgetL n (by omega)]; exact hyn⟩
      obtain ⟨v, _, v', _, w', _, q₁, _, q₂, _, hv, hv', hq₁, hq₂, hθ₂⟩ := hstep k hk
      rw [hv₂] at hθ₂
      rw [hgetL k (by omega), hgetL (k + 1) (by omega), h₂,
        show ExpArith.seqAt K s k = v from hv, show ExpArith.seqAt K s (k + 1) = v' from hv',
        show Nat.pair k v = q₁ from hq₁, show Nat.pair a q₁ = q₂ from hq₂]
      exact ⟨w', hθ₂⟩
  | rfind' c₁ ih₁ =>
    obtain ⟨θ₁, hθ₁, h₁⟩ := ih₁
    let tw5 : L2Term 5 := (L2Term.var 2).lift.lift
    let θ : L2Formula 3 1 := bdEx₂ (.var 0) (.and (natPairEqFormula (.var 3) (.var 4) (.var 0))
      (L2Formula.bdExLe tw5 (.and (.eq (.add (.var 5) (.var 4)) (.var 1))
        (.and (bdEx₂ tw5.lift (.and (natPairEqFormula (.var 3) (.var 1) (.var 6))
            (θ₁.substVars ![.var 6, .zero, .var 7])))
          (L2Formula.bdAllLt (.var 5) (bdEx₃ tw5.lift.lift (.and (.lt .zero (.var 7))
            (.and (natPairEqFormula (.var 3) (.add (.var 6) (.var 4)) (.var 8))
              (θ₁.renameVars ![8, 7, 9])))))))))
    refine ⟨θ, isSigma0_bdEx₂ (.and (isSigma0_natPairEqFormula _ _ _)
      (.bdExLe _ (.and (.eq _ _) (.and (isSigma0_bdEx₂ (.and (isSigma0_natPairEqFormula _ _ _)
        (hθ₁.substVars _))) (.bdAllLt _ (isSigma0_bdEx₃ (.and (.lt _ _)
          (.and (isSigma0_natPairEqFormula _ _ _) (hθ₁.renameVars _))))))))), fun B x y ↦ ?_⟩
    rw [mem_eval_rfind'_iff]
    have hw2 : ∀ w : ℕ, (![x, y, w] : Fin 3 → ℕ) 2 = w := fun _ ↦ rfl
    simp only [θ, tw5, bdEx₃, bdEx₂, L2Formula.holds_bdExLe, L2Formula.holds_bdAllLt,
      L2Formula.holds_and, L2Formula.holds_eq, L2Formula.holds_lt, holds_natPairEqFormula_iff,
      L2Formula.holds_substVars, L2Formula.holds_renameVars, L2Term.eval_lift, L2Term.eval_var,
      L2Term.eval_add, L2Term.eval_zero, Matrix.cons_val_zero, hw2]
    have hv₀ : ∀ w a m₀ d q₀ w₀ : ℕ,
        (fun i : Fin 3 ↦ (![L2Term.var 6, L2Term.zero, L2Term.var 7] i).eval
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y, w] a) m₀) d) q₀) w₀)) =
          ![q₀, 0, w₀] := fun _ _ _ _ _ _ ↦ by ext i; fin_cases i <;> rfl
    have hv₁ : ∀ w a m₀ d i u q w' : ℕ,
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, y, w]
          a) m₀) d) i) u) q) w' ∘ ![8, 7, 9]) = ![q, u, w'] :=
      fun _ _ _ _ _ _ _ _ ↦ by ext j; fin_cases j <;> rfl
    constructor
    · rintro ⟨d, hdy, h0, hlt⟩
      obtain ⟨w₀, hw₀⟩ := (h₁ B _ 0).mp h0
      obtain ⟨W, hW⟩ := exists_bound_forall_lt (n := d)
        (P := fun i W ↦ ∃ u ≤ W, ∃ q ≤ W, ∃ w' ≤ W,
          0 < u ∧ Nat.pair x.unpair.1 (i + x.unpair.2) = q ∧ θ₁.Holds ![q, u, w'] ![B])
        (fun i hi ↦ by
          obtain ⟨u, hne, hu⟩ := hlt i hi; obtain ⟨w', hw'⟩ := (h₁ B _ u).mp hu
          exact ⟨u + Nat.pair x.unpair.1 (i + x.unpair.2) + w', u, by omega, _, by omega,
            w', by omega, Nat.pos_of_ne_zero hne, rfl, hw'⟩)
        (fun _ _ _ hle ⟨u, hu, q, hq, w', hw', r⟩ ↦
          ⟨u, hu.trans hle, q, hq.trans hle, w', hw'.trans hle, r⟩)
      refine ⟨d + Nat.pair x.unpair.1 y + w₀ + W, x.unpair.1, Nat.unpair_left_le x, x.unpair.2,
        Nat.unpair_right_le x, Nat.pair_unpair x, d, by omega, hdy,
        ⟨Nat.pair x.unpair.1 y, by omega, w₀, by omega, rfl, by rw [hv₀]; rwa [← hdy]⟩,
        fun i hi ↦ ?_⟩
      obtain ⟨u, hu, q, hq, w', hw', hpos, hqp, hθ⟩ := hW i hi
      exact ⟨u, by omega, q, by omega, w', by omega, hpos, hqp, by rwa [hv₁]⟩
    · rintro ⟨_, a, _, m₀, _, hpair, d, _, hdy, ⟨q₀, _, w₀, _, hq₀, hw₀⟩, hlt⟩
      have ⟨ha, hm₀⟩ : x.unpair.1 = a ∧ x.unpair.2 = m₀ := by
        rw [← show Nat.pair a m₀ = x from hpair]; simp [Nat.unpair_pair]
      rw [hv₀] at hw₀; rw [ha, hm₀]
      refine ⟨d, hdy, (h₁ B _ 0).mpr ⟨w₀, by
        rwa [show d + m₀ = y from hdy, show Nat.pair a y = q₀ from hq₀]⟩, fun i hi ↦ ?_⟩
      obtain ⟨u, _, q, _, w', _, hpos, hqp, hθ⟩ := hlt i hi
      rw [hv₁] at hθ
      exact ⟨u, Nat.ne_of_gt hpos,
        (h₁ B _ u).mpr ⟨w', (show Nat.pair a (i + m₀) = q from hqp) ▸ hθ⟩⟩

private theorem isTuringIdeal_of_modelsDelta1CA_nat {𝒮 : Set (Set ℕ)}
    (hCA : ModelsDelta1CA ℕ 𝒮) : IsTuringIdeal 𝒮 := by
  refine ⟨⟨∅, hCA.empty_mem⟩, fun A B hB hAB ↦ ?_, fun A B hA hB ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.1 hAB
    obtain ⟨θ, hθ, hiff⟩ := exists_sigma0_eval_code c
    let φ : L2Formula 1 1 := (θ.substVars ![.var 0, .one, .var 1]).ex
    let ψ : L2Formula 1 1 := (θ.substVars ![.var 0, .zero, .var 1]).not.all
    have hv : ∀ (n w : ℕ),
        (fun i : Fin 3 ↦ (![L2Term.var 0, .one, .var 1] i).eval
          (Fin.snoc (Fin.snoc Fin.elim0 n) w)) = ![n, 1, w] ∧
        (fun i : Fin 3 ↦ (![L2Term.var 0, .zero, .var 1] i).eval
          (Fin.snoc (Fin.snoc Fin.elim0 n) w)) = ![n, 0, w] :=
      fun _ _ ↦ ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩
    have hφ_iff : ∀ n : ℕ, φ.Holds (Fin.snoc Fin.elim0 n) ![B] ↔ n ∈ A := fun n ↦ by
      simp only [φ, L2Formula.holds_ex, L2Formula.holds_substVars, (hv n _).1, ← hiff, hc,
        Set.oracle_apply, Part.mem_some_iff]
      by_cases hn : n ∈ A <;> simp [hn]
    have hψ_iff : ∀ n : ℕ, ψ.Holds (Fin.snoc Fin.elim0 n) ![B] ↔ n ∈ A := fun n ↦ by
      simp only [ψ, L2Formula.holds_all, L2Formula.holds_not, L2Formula.holds_substVars,
        (hv n _).2]
      have h0 : (∃ w : ℕ, θ.Holds ![n, 0, w] ![B]) ↔ n ∉ A := by
        rw [← hiff, hc, Set.oracle_apply, Part.mem_some_iff]; by_cases hn : n ∈ A <;> simp [hn]
      exact ⟨fun hall ↦ by by_contra hna; obtain ⟨w, hw⟩ := h0.mpr hna; exact hall w hw,
        fun hn w hw ↦ h0.mp ⟨w, hw⟩ hn⟩
    have hmem := hCA φ ψ (.ex_isSigma0 (hθ.substVars _)) (.all_isSigma0 (hθ.substVars _).not)
      Fin.elim0 ![B] (fun j ↦ by fin_cases j; exact hB) (fun n ↦ (hφ_iff n).trans (hψ_iff n).symm)
    convert hmem using 1; ext n; exact (hφ_iff n).symm
  · let φ : L2Formula 1 2 :=
      (L2Formula.bdExLe (.var 0) (.and (.eq (.mul (.add .one .one) (.var 1)) (.var 0))
          (.mem 0 (.var 1)))).or
      (L2Formula.bdExLe (.var 0) (.and (.eq (.add (.mul (.add .one .one) (.var 1)) .one) (.var 0))
          (.mem 1 (.var 1))))
    have hmem := hCA.mem_of_isSigma0 φ
      (.or (.bdExLe _ (.and (.eq _ _) (.mem _ _))) (.bdExLe _ (.and (.eq _ _) (.mem _ _))))
      Fin.elim0 ![A, B] (fun j ↦ by fin_cases j <;> assumption)
    convert hmem using 1; ext n
    have hv1 : Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 n = ![n] := by ext i; fin_cases i; rfl
    have hv2 : ∀ m : ℕ, Fin.snoc (α := fun _ ↦ ℕ) ![n] m = ![n, m] :=
      fun _ ↦ by ext i; fin_cases i <;> rfl
    simp only [φ, Set.mem_ofPred_eq, hv1, L2Formula.holds_or, L2Formula.holds_bdExLe,
      L2Formula.holds_and, L2Formula.holds_eq, L2Formula.holds_mem, L2Term.eval_var,
      L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      hv2]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp only [Set.two_mul_mem_turingJoin]
      exact ⟨fun hk ↦ Or.inl ⟨k, by omega, by omega, hk⟩, fun h ↦ h.elim
        (fun ⟨m, _, hm, hAm⟩ ↦ (show m = k by omega) ▸ hAm) (fun ⟨m, _, hm, _⟩ ↦ by omega)⟩
    · simp only [Set.two_mul_add_one_mem_turingJoin]
      exact ⟨fun hk ↦ Or.inr ⟨k, by omega, by omega, hk⟩, fun h ↦ h.elim
        (fun ⟨m, _, hm, _⟩ ↦ by omega) (fun ⟨m, _, hm, hBm⟩ ↦ (show m = k by omega) ▸ hBm)⟩

private def finJoin : ∀ {k : ℕ}, (Fin k → Set ℕ) → Set ℕ
  | 0, _ => ∅
  | _ + 1, S => (S 0).turingJoin (finJoin (S ∘ Fin.succ))

private theorem finJoin_mem {𝒮 : Set (Set ℕ)} (hT : IsTuringIdeal 𝒮) :
    ∀ {k : ℕ} {S : Fin k → Set ℕ}, (∀ j, S j ∈ 𝒮) → finJoin S ∈ 𝒮
  | 0, _, _ => hT.empty_mem
  | _ + 1, _, hS => hT.turingJoin_mem (hS 0) (finJoin_mem hT fun j ↦ hS j.succ)

private theorem turingReducible_finJoin :
    ∀ {k : ℕ} (S : Fin k → Set ℕ) (j : Fin k), (S j).oracle ≤ᵀ (finJoin S).oracle
  | 0, _, j => Fin.elim0 j
  | _ + 1, S, j => by
    cases j using Fin.cases with
    | zero => exact (Set.oracle_turingJoin_turingReducible_iff.1 (TuringReducible.refl _)).1
    | succ j =>
      exact (turingReducible_finJoin (S ∘ Fin.succ) j).trans
        (Set.oracle_turingJoin_turingReducible_iff.1 (TuringReducible.refl _)).2

private theorem primrec_two_pow : Primrec (fun n : ℕ ↦ 2 ^ n) :=
  (Primrec.nat_iff.2 Nat.Primrec.pow).comp
    (Primrec₂.natPair.comp (Primrec.const 2) Primrec.id) |>.of_eq fun n ↦ by simp

private theorem computableIn_l2Term_eval {Z : Set ℕ} {α : Type*} [Primcodable α] {m : ℕ}
    (t : L2Term m) {g : α → Fin m → ℕ} (hg : ∀ i, ComputableIn {Z.oracle} (fun a ↦ g a i)) :
    ComputableIn {Z.oracle} (fun a ↦ t.eval (g a)) := by
  induction t with
  | var i => exact hg i
  | zero => exact ComputableIn.const 0
  | one => exact ComputableIn.const 1
  | add _ _ ih₁ ih₂ => exact Primrec.nat_add.computableIn.comp (ih₁.pair ih₂)
  | mul _ _ ih₁ ih₂ => exact Primrec.nat_mul.computableIn.comp (ih₁.pair ih₂)
  | exp2 _ ih => exact primrec_two_pow.computableIn.comp ih

private theorem computableIn_allLe {Z : Set ℕ} {α : Type*} [Primcodable α]
    {p : α × ℕ → Bool} {b : α → ℕ}
    (hp : ComputableIn {Z.oracle} p) (hb : ComputableIn {Z.oracle} b) :
    ∃ f : α → Bool, ComputableIn {Z.oracle} f ∧
      ∀ a, f a = true ↔ ∀ x ≤ b a, p (a, x) = true := by
  let step : α → ℕ × Bool → Bool := fun a q ↦ q.2 && p (a, q.1)
  have hstep : ComputableIn₂ {Z.oracle} step :=
    Primrec.and.computableIn.comp ((ComputableIn.snd.comp ComputableIn.snd).pair
      (hp.comp (ComputableIn.fst.pair (ComputableIn.fst.comp ComputableIn.snd))))
  refine ⟨fun a ↦ Nat.rec true (fun k acc ↦ step a (k, acc)) (b a + 1),
    ComputableIn.nat_rec (Primrec.succ.computableIn.comp hb) (ComputableIn.const true) hstep,
    fun a ↦ ?_⟩
  suffices ∀ n : ℕ,
      Nat.rec true (fun k acc ↦ acc && p (a, k)) n = true ↔ ∀ x < n, p (a, x) = true by
    simpa [step, Nat.lt_succ_iff] using this (b a + 1)
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    simp only [Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ x hx ↦ (Nat.lt_succ_iff_lt_or_eq.mp hx).elim (h1 x) (fun h ↦ h ▸ h2),
      fun h ↦ ⟨fun x hx ↦ h x (Nat.lt_succ_of_lt hx), h n (Nat.lt_succ_self n)⟩⟩

private theorem computableIn_snoc {Z : Set ℕ} {α : Type*} [Primcodable α] {m : ℕ}
    {g : α → Fin m → ℕ} (hg : ∀ i, ComputableIn {Z.oracle} (fun a ↦ g a i)) (i : Fin (m + 1)) :
    ComputableIn {Z.oracle} (fun p : α × ℕ ↦ Fin.snoc (α := fun _ ↦ ℕ) (g p.1) p.2 i) := by
  cases i using Fin.lastCases with
  | last => simpa using ComputableIn.snd
  | cast i => simpa using (hg i).comp ComputableIn.fst

private theorem computableIn_l2Formula_isSigma0 {Z : Set ℕ} {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsSigma0) :
    ∀ {S : Fin k → Set ℕ}, (∀ j, (S j).oracle ≤ᵀ Z.oracle) →
      ∀ {α : Type*} [Primcodable α] {g : α → Fin m → ℕ},
        (∀ i, ComputableIn {Z.oracle} (fun a ↦ g a i)) →
        ∃ b : α → Bool, ComputableIn {Z.oracle} b ∧ ∀ a, b a = true ↔ φ.Holds (g a) S := by
  induction hφ with
  | falsum => intro _ _ _ _ _ _; exact ⟨fun _ ↦ false, ComputableIn.const false, fun _ ↦ by simp⟩
  | eq t₁ t₂ =>
    intro _ _ _ _ g hg; exact ⟨fun a ↦ t₁.eval (g a) == t₂.eval (g a),
      Primrec.beq.computableIn.comp
        ((computableIn_l2Term_eval t₁ hg).pair (computableIn_l2Term_eval t₂ hg)), fun _ ↦ by simp⟩
  | le t₁ t₂ =>
    intro _ _ _ _ g hg
    have hble : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2)) :=
      (Primrec.beq.comp Primrec.nat_sub (Primrec.const 0)).of_eq fun p ↦ by
        by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.sub_eq_zero_iff_le]
    exact ⟨fun a ↦ decide (t₁.eval (g a) ≤ t₂.eval (g a)),
      hble.computableIn.comp
        ((computableIn_l2Term_eval t₁ hg).pair (computableIn_l2Term_eval t₂ hg)), fun _ ↦ by simp⟩
  | mem j t =>
    intro S hSZ _ _ g hg
    have hind := (Set.turingReducible_iff_computableIn_indicator (S j) Z.oracle).1 (hSZ j)
    refine ⟨fun a ↦ (S j).indicator 1 (t.eval (g a)) == 1,
      Primrec.beq.computableIn.comp ((hind.comp (computableIn_l2Term_eval t hg)).pair
        (ComputableIn.const 1)), fun a ↦ by by_cases h : t.eval (g a) ∈ S j <;> simp [h]⟩
  | imp _ _ ih₁ ih₂ =>
    intro S hSZ _ _ g hg
    obtain ⟨b₁, hb₁, h₁⟩ := ih₁ hSZ hg; obtain ⟨b₂, hb₂, h₂⟩ := ih₂ hSZ hg
    refine ⟨fun a ↦ !b₁ a || b₂ a,
      Primrec.or.computableIn.comp ((Primrec.not.computableIn.comp hb₁).pair hb₂), fun a ↦ ?_⟩
    simp only [L2Formula.holds_imp, ← h₁, ← h₂]; cases b₁ a <;> cases b₂ a <;> simp
  | bdAllLe b _ ih =>
    intro S hSZ _ _ g hg
    obtain ⟨bψ, hbψ, hψ⟩ := ih hSZ (computableIn_snoc hg)
    obtain ⟨f, hf, hfiff⟩ := computableIn_allLe hbψ (computableIn_l2Term_eval b hg)
    exact ⟨f, hf, fun a ↦ by
      simp only [L2Formula.holds_bdAllLe]
      exact (hfiff a).trans (forall_congr' fun x ↦ imp_congr_right fun _ ↦ hψ (a, x))⟩
  | bdExLe b _ ih =>
    intro S hSZ _ _ g hg
    obtain ⟨bψ, hbψ, hψ⟩ := ih hSZ (computableIn_snoc hg)
    obtain ⟨f, hf, hfiff⟩ :=
      computableIn_allLe (Primrec.not.computableIn.comp hbψ) (computableIn_l2Term_eval b hg)
    refine ⟨fun a ↦ !f a, Primrec.not.computableIn.comp hf, fun a ↦ ?_⟩
    rw [L2Formula.holds_bdExLe, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hfiff]; push Not
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
      cases h : bψ (a, x) <;> simp [h, ← hψ (a, x)]

private theorem modelsDelta1CA_nat_of_isTuringIdeal {𝒮 : Set (Set ℕ)} (hT : IsTuringIdeal 𝒮) :
    ModelsDelta1CA ℕ 𝒮 := by
  intro m k φ ψ hφ hψ v S hS hequiv
  obtain ⟨θ₁, hθ₁, h₁⟩ := exists_single_ex_of_isSigma1 (modelsISigma_nat 0 𝒮) hφ
  obtain ⟨θ₂, hθ₂, h₂⟩ := exists_single_all_of_isPi1 (modelsISigma_nat 0 𝒮) hψ
  let Z : Set ℕ := finJoin S
  have hSZ : ∀ j, (S j).oracle ≤ᵀ Z.oracle := turingReducible_finJoin S
  let g : ℕ × ℕ → Fin (m + 2) → ℕ := fun p ↦ Fin.snoc (Fin.snoc v p.1) p.2
  have hg : ∀ i, ComputableIn {Z.oracle} (fun p : ℕ × ℕ ↦ g p i) := fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa [g] using ComputableIn.snd
    | cast i =>
      cases i using Fin.lastCases with
      | last => simpa [g] using ComputableIn.fst
      | cast i => simpa [g] using ComputableIn.const (v i)
  obtain ⟨b₁, hb₁, hb₁iff⟩ := computableIn_l2Formula_isSigma0 hθ₁ hSZ hg
  obtain ⟨b₂, hb₂, hb₂iff⟩ := computableIn_l2Formula_isSigma0 hθ₂.not hSZ hg
  let A : Set ℕ := {x : ℕ | φ.Holds (Fin.snoc v x) S}
  have hA₁ : ∀ x, x ∈ A ↔ ∃ y, b₁ (x, y) = true := fun x ↦
    (h₁ (Fin.snoc v x) S).trans (exists_congr fun y ↦ (hb₁iff (x, y)).symm)
  have hA₂ : ∀ x, x ∉ A ↔ ∃ y, b₂ (x, y) = true := fun x ↦ by
    change ¬ φ.Holds (Fin.snoc v x) S ↔ _
    rw [hequiv, h₂]; push Not; exact exists_congr fun y ↦ (hb₂iff (x, y)).symm
  have hrfind : Nat.RecursiveIn {Z.oracle}
      (fun x : ℕ ↦ Nat.rfind fun y ↦ Part.some (b₁ (x, y) || b₂ (x, y))) := by
    refine (Nat.RecursiveIn.rfind (Primrec.not.computableIn.comp
      (Primrec.or.computableIn.comp (hb₁.pair hb₂)))).of_eq fun x ↦ ?_
    congr 1; funext y
    simp only [Encodable.decode_prod_val, Nat.unpair_pair, Encodable.decode_nat, Option.map_some,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some]
    cases b₁ (x, y) <;> cases b₂ (x, y) <;> rfl
  have hcheck : Nat.RecursiveIn {Z.oracle}
      (fun n : ℕ ↦ Part.some (if b₁ n.unpair then 1 else 0)) := by
    have hc : ComputableIn {Z.oracle} (fun p : ℕ × ℕ ↦ if b₁ p then 1 else 0) :=
      (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp hb₁ |>.of_eq
        fun p ↦ by cases b₁ p <;> simp
    unfold ComputableIn RecursiveIn at hc; exact hc.of_eq fun n ↦ by simp
  refine hT.mem_of_turingReducible (finJoin_mem hT hS) <| RecursiveIn.iff_nat.2 <|
    (hcheck.comp ((Nat.Primrec.id.recursiveIn (O := {Z.oracle})).pair hrfind)).of_eq fun x ↦ ?_
  have hex : ∃ y, b₁ (x, y) = true ∨ b₂ (x, y) = true := by
    by_cases hx : x ∈ A
    · obtain ⟨y, hy⟩ := (hA₁ x).mp hx; exact ⟨y, Or.inl hy⟩
    · obtain ⟨y, hy⟩ := (hA₂ x).mp hx; exact ⟨y, Or.inr hy⟩
  have hdom : (Nat.rfind fun y ↦ Part.some (b₁ (x, y) || b₂ (x, y))).Dom :=
    Nat.rfind_dom.2 (let ⟨y, hy⟩ := hex; ⟨y, by simpa using hy, fun _ ↦ trivial⟩)
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
  have hspec : b₁ (x, y) = true ∨ b₂ (x, y) = true := by simpa using (Nat.mem_rfind.1 hy).1
  rw [Part.eq_some_iff.2 hy, Set.oracle_apply]
  suffices (if b₁ (x, y) = true then 1 else 0) = A.indicator (1 : ℕ → ℕ) x by
    simpa [Seq.seq] using congrArg Part.some this
  cases hb : b₁ (x, y) with
  | true => simp [(hA₁ x).mpr ⟨y, hb⟩]
  | false => simp [(hA₂ x).mpr ⟨y, hspec.resolve_left (by simp [hb])⟩]

/-- **$\omega$-model bridge for $\Delta^0_1\text{-}\mathsf{CA}$**: $(\mathbb{N}, \mathcal{S})$
satisfies $\Delta^0_1$-comprehension iff $\mathcal{S}$ is a Turing ideal. -/
theorem modelsDelta1CA_nat_iff_isTuringIdeal {𝒮 : Set (Set ℕ)} :
    ModelsDelta1CA ℕ 𝒮 ↔ IsTuringIdeal 𝒮 :=
  ⟨isTuringIdeal_of_modelsDelta1CA_nat, modelsDelta1CA_nat_of_isTuringIdeal⟩

/-- **$\omega$-model bridge for $\mathsf{RCA}_0^*$**: $(\mathbb{N}, \mathcal{S})$ models
$\mathsf{RCA}_0^*$ iff $\mathcal{S}$ is a Turing ideal. -/
theorem modelsRCA0Star_nat_iff_isTuringIdeal {𝒮 : Set (Set ℕ)} :
    ModelsRCA0Star ℕ 𝒮 ↔ IsTuringIdeal 𝒮 :=
  ⟨fun h ↦ modelsDelta1CA_nat_iff_isTuringIdeal.mp h.2,
   fun h ↦ ⟨modelsISigma_nat 0 𝒮, modelsDelta1CA_nat_iff_isTuringIdeal.mpr h⟩⟩

/-- **$\omega$-model bridge for $\mathsf{RCA}_0$** (Friedman): $(\mathbb{N}, \mathcal{S})$ models
$\mathsf{RCA}_0$ iff $\mathcal{S}$ is a Turing ideal. -/
theorem modelsRCA0_nat_iff_isTuringIdeal {𝒮 : Set (Set ℕ)} :
    ModelsRCA0 ℕ 𝒮 ↔ IsTuringIdeal 𝒮 :=
  ⟨fun h ↦ modelsRCA0Star_nat_iff_isTuringIdeal.mp h.1,
   fun h ↦ ⟨modelsRCA0Star_nat_iff_isTuringIdeal.mpr h, modelsISigma_nat 1 𝒮⟩⟩

private theorem mem_exists_of_jump {𝒮 : Set (Set ℕ)} (hT : IsTuringIdeal 𝒮)
    (hJ : ∀ A ∈ 𝒮, A.jump ∈ 𝒮) {U : Set ℕ} (hU : U ∈ 𝒮) {g : ℕ × ℕ → ℕ}
    (hg : Primrec g) (pos : Bool) :
    {u : ℕ | ∃ x : ℕ, (g (u, x) ∈ U) ↔ pos = true} ∈ 𝒮 := by
  have hsig : TauCeti.ArithmeticalHierarchy.IsSigma U 1
      (fun u : ℕ ↦ ∃ x : ℕ, (g (u, x) ∈ U) ↔ pos = true) :=
    TauCeti.ArithmeticalHierarchy.isSigma_one_iff.2
      ⟨fun p : ℕ × ℕ ↦ U.indicator 1 (g p) == if pos then 1 else 0,
        Primrec.beq.computableIn.comp ((U.computableIn_indicator.comp hg.computableIn).pair
          (ComputableIn.const (if pos then 1 else 0))),
        fun u ↦ exists_congr fun x ↦ by cases pos <;> by_cases hx : g (u, x) ∈ U <;> simp [hx]⟩
  exact hT.mem_of_oneOneReducible (A := {u : ℕ | ∃ x : ℕ, (g (u, x) ∈ U) ↔ pos = true})
    (hJ U hU) hsig.oneOneReducible_jump

private def decodeTupleSnoc : ∀ (m : ℕ), ℕ → Fin m → ℕ
  | 0, _ => Fin.elim0
  | m + 1, u => Fin.snoc (decodeTupleSnoc m u.unpair.1) u.unpair.2

private def encodeTupleSnoc : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (encodeTupleSnoc (fun i ↦ v i.castSucc)) (v (Fin.last _))

private theorem decodeTupleSnoc_encodeTupleSnoc :
    ∀ {m : ℕ} (v : Fin m → ℕ), decodeTupleSnoc m (encodeTupleSnoc v) = v
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | _ + 1, v => by
    simp only [decodeTupleSnoc, encodeTupleSnoc, Nat.unpair_pair, decodeTupleSnoc_encodeTupleSnoc]
    ext i; cases i using Fin.lastCases <;> simp

private theorem primrec_decodeTupleSnoc :
    ∀ {m : ℕ} (i : Fin m), Primrec (fun u : ℕ ↦ decodeTupleSnoc m u i)
  | 0, i => Fin.elim0 i
  | _ + 1, i => by
    cases i using Fin.lastCases with
    | last => simpa [decodeTupleSnoc] using Primrec.snd.comp Primrec.unpair
    | cast i => simpa [decodeTupleSnoc] using
        (primrec_decodeTupleSnoc i).comp (Primrec.fst.comp Primrec.unpair)

private theorem primrec_l2Term_decodeTupleSnoc {m : ℕ} (t : L2Term m) :
    Primrec (fun u : ℕ ↦ t.eval (decodeTupleSnoc m u)) := by
  induction t with
  | var i => exact primrec_decodeTupleSnoc i
  | zero => exact Primrec.const 0
  | one => exact Primrec.const 1
  | add _ _ ih₁ ih₂ => exact Primrec.nat_add.comp ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact Primrec.nat_mul.comp ih₁ ih₂
  | exp2 _ ih => exact primrec_two_pow.comp ih

private theorem set_mem_of_l2Formula_jump {𝒮 : Set (Set ℕ)}
    (hT : IsTuringIdeal 𝒮) (hJ : ∀ A ∈ 𝒮, A.jump ∈ 𝒮) {m k : ℕ} (φ : L2Formula m k) :
    ∀ {S : Fin k → Set ℕ}, (∀ j, S j ∈ 𝒮) →
      {u : ℕ | φ.Holds (decodeTupleSnoc m u) S} ∈ 𝒮 := by
  induction φ with
  | falsum => intro _ _; simpa using hT.empty_mem
  | eq t₁ t₂ =>
    intro _ _; exact hT.mem_of_computablePred (Primrec.eq.comp
      (primrec_l2Term_decodeTupleSnoc t₁) (primrec_l2Term_decodeTupleSnoc t₂)).computablePred
  | le t₁ t₂ =>
    intro _ _; exact hT.mem_of_computablePred (Primrec.nat_le.comp
      (primrec_l2Term_decodeTupleSnoc t₁) (primrec_l2Term_decodeTupleSnoc t₂)).computablePred
  | mem j t =>
    intro S hS; exact hT.mem_of_manyOneReducible (hS j)
      ⟨fun u ↦ t.eval (decodeTupleSnoc _ u), (primrec_l2Term_decodeTupleSnoc t).to_comp,
        fun _ ↦ Iff.rfl⟩
  | imp _ _ ih₁ ih₂ =>
    intro S hS; convert hT.union_mem (hT.compl_mem (ih₁ hS)) (ih₂ hS) using 1
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, L2Formula.holds_imp]
    tauto
  | all _ ih =>
    intro S hS
    convert hT.compl_mem (mem_exists_of_jump hT hJ (ih hS) Primrec₂.natPair false) using 1
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, L2Formula.holds_all, Bool.false_eq_true,
      iff_false, not_exists, not_not, decodeTupleSnoc, Nat.unpair_pair]

/-- **Jump characterization of $\mathsf{ACA}_0$ $\omega$-models (`L2Formula` form)**:
$(\mathbb{N}, \mathcal{S})$ models $\mathsf{ACA}_0$ iff $\mathcal{S}$ is a Turing ideal closed
under the Turing jump $A \mapsto A'$. -/
theorem modelsACA0_nat_iff_isTuringIdeal_jump {𝒮 : Set (Set ℕ)} :
    ModelsACA0 ℕ 𝒮 ↔ IsTuringIdeal 𝒮 ∧ ∀ A ∈ 𝒮, A.jump ∈ 𝒮 := by
  refine ⟨fun hACA ↦ ⟨modelsRCA0_nat_iff_isTuringIdeal.mp hACA.1, fun B hB ↦ ?_⟩,
    fun ⟨hT, hJ⟩ ↦ ⟨modelsRCA0_nat_iff_isTuringIdeal.mpr hT, fun {m k} φ v S hS ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := Code.exists_code.1 B.recursiveIn_eval_diag
    obtain ⟨θ, _, hiff⟩ := exists_sigma0_eval_code c
    let φ : L2Formula 1 1 := (θ.renameVars ![0, 1, 2]).ex.ex
    convert hACA.2 φ Fin.elim0 ![B] (fun j ↦ by fin_cases j; exact hB) using 1; ext e
    simp only [Set.mem_jump, Set.mem_ofPred_eq, φ, L2Formula.holds_ex, L2Formula.holds_renameVars]
    have hdom : (Code.eval B.oracle (Denumerable.ofNat Code e) e).Dom ↔
        (Code.eval B.oracle c e).Dom := by have := congrFun hc e; simp [this]
    rw [hdom, Part.dom_iff_mem]
    refine exists_congr fun y ↦ (hiff B e y).trans (exists_congr fun w ↦ ?_)
    rw [show (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 e) y) w ∘ ![0, 1, 2]) = ![e, y, w] by
      ext i; fin_cases i <;> rfl]
  · refine hT.mem_of_manyOneReducible (set_mem_of_l2Formula_jump hT hJ φ hS)
      ⟨fun x ↦ Nat.pair (encodeTupleSnoc v) x,
        (Primrec₂.natPair.comp (Primrec.const (encodeTupleSnoc v)) Primrec.id).to_comp, fun x ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, decodeTupleSnoc, Nat.unpair_pair, decodeTupleSnoc_encodeTupleSnoc]

private def decodeTupleCons : ∀ (m : ℕ), ℕ → Fin m → ℕ
  | 0, _ => Fin.elim0
  | m + 1, u => Fin.cons u.unpair.1 (decodeTupleCons m u.unpair.2)

private theorem primrec_decodeTupleCons :
    ∀ {m : ℕ} (i : Fin m), Primrec (fun u : ℕ ↦ decodeTupleCons m u i)
  | 0, i => Fin.elim0 i
  | _ + 1, i => by
    cases i using Fin.cases with
    | zero => simpa [decodeTupleCons] using Primrec.fst.comp Primrec.unpair
    | succ i => simpa [decodeTupleCons] using
        (primrec_decodeTupleCons i).comp (Primrec.snd.comp Primrec.unpair)

private theorem primrecRel_kleeneBrouwerLT :
    PrimrecRel (fun σ τ : List ℕ ↦ List.kleeneBrouwerLT σ τ) := by
  have hchar : ∀ σ τ : List ℕ, List.kleeneBrouwerLT σ τ ↔
      (∃ i < σ.length, i < τ.length ∧ (∀ j < i, σ.getD j 0 = τ.getD j 0) ∧
        σ.getD i 0 < τ.getD i 0) ∨
      (τ.length < σ.length ∧ ∀ j < τ.length, σ.getD j 0 = τ.getD j 0) := by
    intro σ; induction σ with
    | nil => intro τ; simp [List.not_kleeneBrouwerLT_nil]
    | cons a σ ih =>
      intro τ; cases τ with
      | nil => simp [List.kleeneBrouwerLT_cons_nil]
      | cons b τ =>
        simp only [List.kleeneBrouwerLT_cons_cons, ih τ, List.length_cons]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with hab | ⟨rfl, ⟨i, hi1, hi2, hp, hlt⟩ | ⟨hl, hp⟩⟩
          · exact Or.inl ⟨0, by omega, by omega, fun j hj ↦ by omega, hab⟩
          · exact Or.inl ⟨i + 1, by omega, by omega,
              fun j hj ↦ by cases j with | zero => rfl | succ j => exact hp j (by omega), hlt⟩
          · exact Or.inr ⟨by omega,
              fun j hj ↦ by cases j with | zero => rfl | succ j => exact hp j (by omega)⟩
        · rcases h with ⟨i, hi1, hi2, hp, hlt⟩ | ⟨hl, hp⟩
          · cases i with
            | zero => exact Or.inl hlt
            | succ i => exact Or.inr ⟨hp 0 (by omega),
                Or.inl ⟨i, by omega, by omega, fun j hj ↦ hp (j + 1) (by omega), hlt⟩⟩
          · exact Or.inr ⟨hp 0 (by omega), Or.inr ⟨by omega, fun j hj ↦ hp (j + 1) (by omega)⟩⟩
  have heqAt : PrimrecRel (fun (p : List ℕ × List ℕ) (j : ℕ) ↦ p.1.getD j 0 = p.2.getD j 0) :=
    Primrec.eq.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hpreEq : PrimrecRel (fun (p : List ℕ × List ℕ) (i : ℕ) ↦
      ∀ j < i, p.1.getD j 0 = p.2.getD j 0) :=
    PrimrecRel.forall_lt_bound (b := fun q : (List ℕ × List ℕ) × ℕ ↦ q.2) Primrec.snd
      (heqAt.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hleft : PrimrecPred (fun p : List ℕ × List ℕ ↦ ∃ i < p.1.length, i < p.2.length ∧
      (∀ j < i, p.1.getD j 0 = p.2.getD j 0) ∧ p.1.getD i 0 < p.2.getD i 0) :=
    PrimrecRel.exists_lt_bound (Primrec.list_length.comp Primrec.fst) <|
      (Primrec.nat_lt.comp Primrec.snd
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))).and
        (hpreEq.and (Primrec.nat_lt.comp
          ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  have hright : PrimrecPred (fun p : List ℕ × List ℕ ↦
      p.2.length < p.1.length ∧ ∀ j < p.2.length, p.1.getD j 0 = p.2.getD j 0) :=
    (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)).and
      (PrimrecRel.forall_lt_bound (Primrec.list_length.comp Primrec.snd) heqAt)
  exact (hleft.or hright).of_eq fun p ↦ (hchar p.1 p.2).symm

private theorem primrec_arithTerm_eval {m : ℕ} (t : ArithTerm m) :
    Primrec (fun u : ℕ ↦ t.eval (decodeTupleCons m u)) := by
  have hdec : Primrec (Denumerable.ofNat (List ℕ)) := Primrec.ofNat (List ℕ)
  induction t with
  | var i => exact primrec_decodeTupleCons i
  | const c => exact Primrec.const c
  | succ _ ih => exact Primrec.succ.comp ih
  | pred _ ih => exact Primrec.pred.comp ih
  | double _ ih => exact (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).comp ih
  | half _ ih => exact (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).comp ih
  | unpair1 _ ih => exact (Primrec.fst.comp Primrec.unpair).comp ih
  | unpair2 _ ih => exact (Primrec.snd.comp Primrec.unpair).comp ih
  | seqLength _ ih =>
    exact (Primrec.list_length.comp hdec).comp ih |>.of_eq fun u ↦ by
      simp [seqLength_def, decodeSeq_eq_ofNat]
  | seqLast _ ih =>
    have hlast : Primrec (fun l : List ℕ ↦ l.getLastD 0) :=
      (Primrec.list_getD 0).comp Primrec.list_reverse (Primrec.const 0) |>.of_eq fun l ↦ by
        cases l using List.reverseRecOn with | nil => rfl | append_singleton l a => simp
    exact (hlast.comp hdec).comp ih |>.of_eq fun u ↦ by simp [seqLast_def, decodeSeq_eq_ofNat]
  | add _ _ ih₁ ih₂ => exact Primrec.nat_add.comp ih₁ ih₂
  | sub _ _ ih₁ ih₂ => exact Primrec.nat_sub.comp ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact Primrec.nat_mul.comp ih₁ ih₂
  | div _ _ ih₁ ih₂ => exact Primrec.nat_div.comp ih₁ ih₂
  | mod _ _ ih₁ ih₂ => exact Primrec.nat_mod.comp ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact Primrec₂.natPair.comp ih₁ ih₂
  | seqCons _ _ ih₁ ih₂ =>
    exact (Primrec.succ.comp Primrec₂.natPair).comp (ih₁.pair ih₂) |>.of_eq fun _ ↦ rfl
  | seqGet _ _ ih₁ ih₂ =>
    exact ((Primrec.list_getD 0).comp (hdec.comp Primrec.fst) Primrec.snd).comp
      (ih₁.pair ih₂) |>.of_eq fun u ↦ by simp [seqGet_def, decodeSeq_eq_ofNat]
  | seqTake _ _ ih₁ ih₂ =>
    have htake : Primrec (fun p : List ℕ × ℕ ↦ p.1.take p.2) :=
      (Primrec.nat_rec' Primrec.snd (Primrec.const ([] : List ℕ)) <|
        (Primrec.option_casesOn
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd) (Primrec.list_concat.comp
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).to₂).of_eq
        fun p ↦ by
          induction p.2 with
          | zero => simp
          | succ n ih => simp only [ih, List.take_add_one]; cases p.1[n]? <;> simp
    exact (Primrec.encode.comp (htake.comp ((hdec.comp Primrec.fst).pair Primrec.snd))).comp
      (ih₁.pair ih₂) |>.of_eq fun u ↦ by simp [seqTake_def, encodeSeq_eq_encode, decodeSeq_eq_ofNat]
  | seqAppend _ _ ih₁ ih₂ =>
    exact (Primrec.encode.comp (Primrec.list_append.comp (hdec.comp Primrec.fst)
      (hdec.comp Primrec.snd))).comp (ih₁.pair ih₂) |>.of_eq fun u ↦ by
        simp [seqAppend_def, encodeSeq_eq_encode, decodeSeq_eq_ofNat]
  | eqInd _ _ ih₁ ih₂ => exact (Primrec.ite Primrec.eq (.const 1) (.const 0)).comp (ih₁.pair ih₂)
  | ltInd _ _ ih₁ ih₂ =>
    exact (Primrec.ite Primrec.nat_lt (.const 1) (.const 0)).comp (ih₁.pair ih₂)
  | leInd _ _ ih₁ ih₂ =>
    exact (Primrec.ite Primrec.nat_le (.const 1) (.const 0)).comp (ih₁.pair ih₂)
  | kbLtInd _ _ ih₁ ih₂ =>
    exact (Primrec.ite (primrecRel_kleeneBrouwerLT.comp (hdec.comp Primrec.fst)
        (hdec.comp Primrec.snd)) (.const 1) (.const 0)).comp (ih₁.pair ih₂) |>.of_eq fun u ↦ by
      simp [ArithTerm.eval_kbLtInd, decodeSeq_eq_ofNat]

private theorem set_mem_of_arithFormula_jump {𝒮 : Set (Set ℕ)}
    (hT : IsTuringIdeal 𝒮) (hJ : ∀ A ∈ 𝒮, A.jump ∈ 𝒮) {m k : ℕ} (φ : ArithFormula m k) :
    ∀ {Y : Fin k → Set ℕ}, (∀ j, Y j ∈ 𝒮) →
      {u : ℕ | φ.Holds (decodeTupleCons m u) Y} ∈ 𝒮 := by
  induction φ with
  | bot => intro _ _; simpa using hT.empty_mem
  | eq t₁ t₂ =>
    intro _ _; exact hT.mem_of_computablePred (Primrec.eq.comp
      (primrec_arithTerm_eval t₁) (primrec_arithTerm_eval t₂)).computablePred
  | mem i t =>
    intro Y hY; exact hT.mem_of_manyOneReducible (hY i)
      ⟨fun u ↦ t.eval (decodeTupleCons _ u), (primrec_arithTerm_eval t).to_comp, fun _ ↦ Iff.rfl⟩
  | not _ ih => intro _ hY; exact hT.compl_mem (ih hY)
  | and _ _ ih₁ ih₂ => intro _ hY; exact hT.inter_mem (ih₁ hY) (ih₂ hY)
  | or _ _ ih₁ ih₂ => intro _ hY; exact hT.union_mem (ih₁ hY) (ih₂ hY)
  | imp _ _ ih₁ ih₂ =>
    intro Y hY; convert hT.union_mem (hT.compl_mem (ih₁ hY)) (ih₂ hY) using 1
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, ArithFormula.holds_imp]
    tauto
  | ex _ ih =>
    intro Y hY
    convert mem_exists_of_jump hT hJ (ih hY) (Primrec₂.natPair.comp Primrec.snd Primrec.fst)
      true using 1
    ext u; simp only [Set.mem_ofPred_eq, ArithFormula.holds_ex, iff_true, decodeTupleCons,
      Nat.unpair_pair]
  | all _ ih =>
    intro Y hY
    convert hT.compl_mem (mem_exists_of_jump hT hJ (ih hY)
      (Primrec₂.natPair.comp Primrec.snd Primrec.fst) false) using 1
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ArithFormula.holds_all,
      Bool.false_eq_true, iff_false, not_exists, not_not, decodeTupleCons, Nat.unpair_pair]

/-- **Jump characterization of $\mathsf{ACA}_0$ $\omega$-models (`ArithFormula` form)**:
`IsACA0Model 𝒮` holds iff $\mathcal{S}$ is a Turing ideal closed under the Turing jump. -/
theorem isACA0Model_iff_isTuringIdeal_jump {𝒮 : Set (Set ℕ)} :
    IsACA0Model 𝒮 ↔ IsTuringIdeal 𝒮 ∧ ∀ A ∈ 𝒮, A.jump ∈ 𝒮 := by
  refine ⟨fun hM ↦ ⟨hM.isTuringIdeal, fun _ hA ↦ hM.jump_mem hA⟩,
    fun ⟨hT, hJ⟩ ↦ ⟨hT.empty_mem, fun {k} φ Y hY ↦ ?_⟩⟩
  refine hT.mem_of_manyOneReducible (set_mem_of_arithFormula_jump hT hJ φ hY)
    ⟨fun n ↦ Nat.pair n 0, (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp, fun n ↦ ?_⟩
  simp only [ArithFormula.mem_comprehensionSet_iff, Set.mem_ofPred_eq,
    show decodeTupleCons 1 (Nat.pair n 0) = ![n] by ext i; fin_cases i; simp [decodeTupleCons]]

/-- **$\omega$-model bridge for $\mathsf{ACA}_0$**: the general second-order definition
`ModelsACA0 ℕ 𝒮` in $\mathcal{L}_2^{\mathrm{exp}}$ coincides with `IsACA0Model 𝒮`. -/
theorem modelsACA0_nat_iff_isACA0Model {𝒮 : Set (Set ℕ)} :
    ModelsACA0 ℕ 𝒮 ↔ IsACA0Model 𝒮 :=
  modelsACA0_nat_iff_isTuringIdeal_jump.trans isACA0Model_iff_isTuringIdeal_jump.symm

/-- Non-vacuity witness: the computable $\omega$-model $\mathsf{REC}$ satisfies $\mathsf{RCA}_0$. -/
theorem modelsRCA0_nat_computableOmegaModel : ModelsRCA0 ℕ computableOmegaModel :=
  modelsRCA0_nat_iff_isTuringIdeal.mpr isTuringIdeal_computableOmegaModel

/-- Separation witness: $\mathsf{REC}$ refutes $\mathsf{ACA}_0$. -/
theorem not_modelsACA0_nat_computableOmegaModel : ¬ ModelsACA0 ℕ computableOmegaModel :=
  fun h ↦ not_isACA0Model_computableOmegaModel (modelsACA0_nat_iff_isACA0Model.mp h)

/-- Strict separation of $\mathsf{RCA}_0$ from $\mathsf{ACA}_0$ on $\omega$-models. -/
theorem exists_modelsRCA0_not_modelsACA0 :
    ∃ 𝒮 : Set (Set ℕ), ModelsRCA0 ℕ 𝒮 ∧ ¬ ModelsACA0 ℕ 𝒮 :=
  ⟨computableOmegaModel, modelsRCA0_nat_computableOmegaModel,
    not_modelsACA0_nat_computableOmegaModel⟩

/-- Nonstandard separation witness: `(ElemCut, ElemCut.Delta1Def)` models $\mathsf{RCA}_0^*$
while refuting $\mathsf{RCA}_0$. -/
theorem modelsRCA0Star_elemCut_and_not_modelsRCA0 :
    ModelsRCA0Star ElemCut ElemCut.Delta1Def ∧ ¬ ModelsRCA0 ElemCut ElemCut.Delta1Def :=
  ⟨ElemCut.modelsRCA0Star, ElemCut.not_modelsRCA0⟩

end OmegaModelBridges
