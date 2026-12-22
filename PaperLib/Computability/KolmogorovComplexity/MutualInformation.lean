module

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.Computability.KolmogorovComplexity.Kraft
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
public import PaperLib.Computability.KolmogorovComplexity.Symmetry
public import PaperLib.Computability.KolmogorovComplexity.UpperBound

/-!
# Conditional Prefix-Free Complexity Chaining, Mutual Information, and Information Distance

This module develops fundamental calculus properties of conditional prefix-free Kolmogorov
complexity $K_U(x \mid y)$ on the universal prefix-free machine `Computability.univPrefixMachine`:

- **Strict positivity**: every halting program on `univPrefixMachine` is nonempty, giving
  $1 \le K_U(x \mid y)$ and $1 \le K_U(x)$.
- **Conditional triangle inequality**: sequential chaining of two prefix-free Kleene codes yields a
  uniform constant $c_{\mathrm{trans}} \in \mathbb{N}$ such that
  $K_U(x \mid z) \le K_U(x \mid y) + K_U(y \mid z) + c_{\mathrm{trans}}$ for all binary words
  $x, y, z \in \{0,1\}^*$.
- **Self-conditioning and pairing projection bounds**: $K_U(x \mid x) \le c_{\mathrm{self}}$,
  $K_U(y \mid \langle y, z \rangle_{\mathrm{sd}}) \le c_{\mathrm{fst}}$,
  $K_U(z \mid \langle y, z \rangle_{\mathrm{sd}}) \le c_{\mathrm{snd}}$, and monotonicity under
  conditioning on a self-delimiting pair.
- **Prefix algorithmic mutual information**:
  $I_K(x : y) := K_U(y) - K_U(y \mid x)$ (in $\mathbb{Z}$ and $\mathbb{R}$) and conditional mutual
  information $I_K(x : y \mid z) := K_U(y \mid z) - K_U(y \mid \langle z, x \rangle_{\mathrm{sd}})$,
  with upper/lower bounds, self-information lower bound, and telescoping decomposition.
- **Algorithmic information distance**:
  $E_K(x, y) := 0$ if $x = y$ and $\max(K_U(x \mid y), K_U(y \mid x))$ otherwise, satisfying
  $E_K(x, y) = 0 \iff x = y$, symmetry, and the approximate triangle inequality up to
  $c_{\mathrm{trans}}$.

## Main declarations

- `Computability.one_le_prefixComplexityCond`, `Computability.one_le_prefixComplexity`
- `Computability.exists_prefixComplexityCond_trans`, `Computability.prefixTransConst`,
  `Computability.prefixComplexityCond_le_add_trans`
- `Computability.exists_prefixComplexityCond_self_le`, `Computability.prefixSelfConst`,
  `Computability.prefixComplexityCond_self_le`
- `Computability.prefixDropCondConst`, `Computability.prefixComplexityCond_le_prefixComplexity_add`,
  `Computability.prefixPairCondConst`, `Computability.prefixComplexityCond_pairStrings_le`
- `Computability.exists_prefixComplexityCond_fst_pairStrings_le`,
  `Computability.exists_prefixComplexityCond_snd_pairStrings_le`,
  `Computability.exists_prefixComplexityCond_pairStrings_le_left`,
  `Computability.exists_prefixComplexityCond_pairStrings_le_right`
- `Computability.prefixMutualInfo`, `Computability.prefixMutualInfoReal`,
  `Computability.prefixMutualInfoCondReal`
- `Computability.prefixInfoDist`, `Computability.prefixInfoDist_eq_zero_iff`,
  `Computability.prefixInfoDist_le_add_trans`

## References

* Elija Perrier, *Watts-per-Intelligence Part II: Algorithmic Catalysis*, arXiv:2604.20897
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

open scoped KolmogorovComplexity

/-! ### Section 1: Strict Positivity, Chaining, and Self-Conditioning -/

section ConditionalChaining

/-- Every halting program on `univPrefixMachine` is nonempty, so conditional prefix-free
Kolmogorov complexity is at least `1`. -/
theorem one_le_prefixComplexityCond (x y : List Bool) :
    1 ≤ prefixComplexityCond x y := by
  obtain ⟨p, hlen, hp⟩ := exists_prog_prefixComplexityCond x y
  have hne : p ≠ [] := ne_nil_of_mem_univPrefixMachine hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  omega

/-- Unconditional prefix-free Kolmogorov complexity is at least `1` for every binary word. -/
theorem one_le_prefixComplexity (x : List Bool) :
    1 ≤ prefixComplexity x := by
  rw [prefixComplexity_def]
  exact one_le_prefixComplexityCond x []

@[irreducible]
private def chainPrefixCombine
    (a : ((List Bool × List Bool) × List Bool) × (Option (List Bool) × Option (List Bool))) :
    Option (List Bool) :=
  if a.1.1.1 ++ a.1.1.2 = a.1.2 ∧ a.2.1.isSome = true then a.2.2 else none

private lemma chainPrefixCombine_def (q₁ q₂ w : List Bool) (o₁ o₂ : Option (List Bool)) :
    chainPrefixCombine (((q₁, q₂), w), (o₁, o₂)) =
      if q₁ ++ q₂ = w ∧ o₁.isSome = true then o₂ else none := by
  unfold chainPrefixCombine; rfl

private lemma primrec_chainPrefixCombine :
    Primrec chainPrefixCombine := by
  unfold chainPrefixCombine
  have hq₁ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hq₂ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hw : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.2) :=
    Primrec.snd.comp Primrec.fst
  have ho₁ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.1) :=
    Primrec.fst.comp Primrec.snd
  have ho₂ : Primrec (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.2) :=
    Primrec.snd.comp Primrec.snd
  have heq : PrimrecPred (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.1.1.1 ++ a.1.1.2 = a.1.2) :=
    Primrec.eq.comp (Primrec.list_append.comp hq₁ hq₂) hw
  have his₁ : PrimrecPred (fun a : ((List Bool × List Bool) × List Bool) ×
      (Option (List Bool) × Option (List Bool)) ↦ a.2.1.isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp ho₁) (Primrec.const true)
  exact Primrec.ite (heq.and his₁) ho₂ (Primrec.const none)

@[irreducible]
private def stageEvalPair (c : Nat.Partrec.Code) (ys : List Bool × ℕ) : Option (List Bool) :=
  evalPrefixStage c (stageProg ys.2) ys.1 ys.2

private lemma stageEvalPair_def (c : Nat.Partrec.Code) (y : List Bool) (s : ℕ) :
    stageEvalPair c (y, s) = evalPrefixStage c (stageProg s) y s := by
  unfold stageEvalPair; rfl

private lemma primrec_stageEvalPair (c : Nat.Partrec.Code) :
    Primrec (stageEvalPair c) := by
  unfold stageEvalPair
  exact primrec_evalPrefixStage_stageProg c

private def chainPrefixStage (c₁ c₂ : Nat.Partrec.Code) (w z : List Bool) (s : ℕ) :
    Option (List Bool) :=
  let o₁ := stageEvalPair c₁ (z, s.unpair.1)
  chainPrefixCombine
    (((stageProg s.unpair.1, stageProg s.unpair.2), w),
      (o₁, stageEvalPair c₂ (o₁.getD [], s.unpair.2)))

private lemma primrec_chainPrefixStage (c₁ c₂ : Nat.Partrec.Code) :
    Primrec (fun wzs : (List Bool × List Bool) × ℕ ↦
      chainPrefixStage c₁ c₂ wzs.1.1 wzs.1.2 wzs.2) := by
  have hs₁ : Primrec (fun wzs : (List Bool × List Bool) × ℕ ↦ wzs.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hs₂ : Primrec (fun wzs : (List Bool × List Bool) × ℕ ↦ wzs.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hz : Primrec (fun wzs : (List Bool × List Bool) × ℕ ↦ wzs.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun wzs : (List Bool × List Bool) × ℕ ↦ wzs.1.1) :=
    Primrec.fst.comp Primrec.fst
  have ho₁ : Primrec (fun wzs : (List Bool × List Bool) × ℕ ↦
      stageEvalPair c₁ (wzs.1.2, wzs.2.unpair.1)) :=
    (primrec_stageEvalPair c₁).comp (hz.pair hs₁)
  have ho₂ : Primrec (fun wzs : (List Bool × List Bool) × ℕ ↦
      stageEvalPair c₂
        ((stageEvalPair c₁ (wzs.1.2, wzs.2.unpair.1)).getD [], wzs.2.unpair.2)) :=
    (primrec_stageEvalPair c₂).comp
      ((Primrec.option_getD.comp ho₁ (Primrec.const [])).pair hs₂)
  exact primrec_chainPrefixCombine.comp
    ((((primrec_stageProg.comp hs₁).pair (primrec_stageProg.comp hs₂)).pair hw).pair
      (ho₁.pair ho₂))

private def chainPrefixMachine (c₁ c₂ : Nat.Partrec.Code) (w z : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (chainPrefixStage c₁ c₂ w z)

private lemma mem_chainPrefixStage_decomp {c₁ c₂ : Nat.Partrec.Code}
    {w z x : List Bool} {s : ℕ} (h : x ∈ chainPrefixStage c₁ c₂ w z s) :
    ∃ q₁ q₂ y : List Bool, w = q₁ ++ q₂ ∧
      y ∈ evalPrefixCode c₁ q₁ z ∧ x ∈ evalPrefixCode c₂ q₂ y := by
  simp only [chainPrefixStage, chainPrefixCombine_def, stageEvalPair_def, Option.mem_def] at h
  split_ifs at h with hcond
  rcases hcond with ⟨hw, hs₁⟩
  rcases Option.isSome_iff_exists.mp hs₁ with ⟨y, hy⟩
  simp only [hy, Option.getD_some] at h
  exact ⟨stageProg s.unpair.1, stageProg s.unpair.2, y, hw.symm,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.1, hy⟩,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.2, h⟩⟩

private lemma mem_chainPrefixMachine_iff {c₁ c₂ : Nat.Partrec.Code} {w z x : List Bool} :
    x ∈ chainPrefixMachine c₁ c₂ w z ↔ ∃ s : ℕ, x ∈ chainPrefixStage c₁ c₂ w z s := by
  refine ⟨Nat.rfindOpt_spec, fun ⟨s, hs⟩ ↦ ?_⟩
  have hdom : (chainPrefixMachine c₁ c₂ w z).Dom := Nat.rfindOpt_dom.mpr ⟨s, x, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨q₁, r₁, y₁, hw₁, hy₁, hx₁⟩ := mem_chainPrefixStage_decomp hs
  obtain ⟨q₂, r₂, y₂, hw₂, hy₂, hx₂⟩ := mem_chainPrefixStage_decomp hs'
  have hpref : q₁ ++ r₁ <+: q₂ ++ r₂ := by rw [← hw₁, ← hw₂]
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hy₁.fst hy₂.fst hpref
  obtain rfl : y₁ = y₂ := Part.mem_unique hy₁ hy₂
  obtain rfl : r₁ = r₂ := isPrefixFree_dom_evalPrefixCode c₂ y₁ r₁ hx₁.fst r₂ hx₂.fst
    ((List.prefix_append_right_inj q₁).mp hpref)
  rw [Part.mem_unique hx₁ hx₂]
  exact Part.get_mem hdom

private lemma mem_chainPrefixMachine_of_mem {c₁ c₂ : Nat.Partrec.Code}
    {q₁ q₂ z y x : List Bool}
    (hy : y ∈ evalPrefixCode c₁ q₁ z) (hx : x ∈ evalPrefixCode c₂ q₂ y) :
    x ∈ chainPrefixMachine c₁ c₂ (q₁ ++ q₂) z := by
  rcases mem_evalPrefixCode_iff.mp hy with ⟨s₁, hs₁⟩
  rcases mem_evalPrefixCode_iff.mp hx with ⟨s₂, hs₂⟩
  have hq₁ := stageProg_eq_of_mem_evalPrefixStage hs₁
  have hq₂ := stageProg_eq_of_mem_evalPrefixStage hs₂
  rw [mem_chainPrefixMachine_iff]
  refine ⟨Nat.pair s₁ s₂, ?_⟩
  simp only [chainPrefixStage, chainPrefixCombine_def, stageEvalPair_def,
    Nat.unpair_pair, Option.mem_def, hq₁, hq₂]
  rw [Option.mem_def] at hs₁ hs₂
  simp [hs₁, hs₂]

private lemma isPrefixFreeMachine_chainPrefixMachine (c₁ c₂ : Nat.Partrec.Code) :
    IsPrefixFreeMachine (chainPrefixMachine c₁ c₂) := by
  refine ⟨Partrec.rfindOpt (primrec_chainPrefixStage c₁ c₂).to_comp.to₂,
    fun z w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hw₁ with ⟨x₁, hx₁⟩
  rcases Part.dom_iff_mem.mp hw₂ with ⟨x₂, hx₂⟩
  rcases mem_chainPrefixMachine_iff.mp hx₁ with ⟨s₁, hs₁⟩
  rcases mem_chainPrefixMachine_iff.mp hx₂ with ⟨s₂, hs₂⟩
  obtain ⟨q₁, r₁, y₁, rfl, hy₁, hx₁'⟩ := mem_chainPrefixStage_decomp hs₁
  obtain ⟨q₂, r₂, y₂, rfl, hy₂, hx₂'⟩ := mem_chainPrefixStage_decomp hs₂
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hy₁.fst hy₂.fst hpref
  obtain rfl : y₁ = y₂ := Part.mem_unique hy₁ hy₂
  rw [isPrefixFree_dom_evalPrefixCode c₂ y₁ r₁ hx₁'.fst r₂ hx₂'.fst
    ((List.prefix_append_right_inj q₁).mp hpref)]

/-- Conditional triangle inequality for prefix-free Kolmogorov complexity on
`Computability.univPrefixMachine`: there exists a uniform constant `c : ℕ` such that
$K_U(x \mid z) \le K_U(x \mid y) + K_U(y \mid z) + c$ for all binary words `x`, `y`, and `z`. -/
theorem exists_prefixComplexityCond_trans :
    ∃ c : ℕ, ∀ x y z : List Bool,
      prefixComplexityCond x z ≤ prefixComplexityCond x y + prefixComplexityCond y z + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_chainPrefixMachine univPrefixCode univPrefixCode)
  refine ⟨c, fun x y z ↦ ?_⟩
  obtain ⟨q₁, hlen₁, hy⟩ := exists_prog_prefixComplexityCond y z
  obtain ⟨q₂, hlen₂, hx⟩ := exists_prog_prefixComplexityCond x y
  rw [← evalPrefixCode_univPrefixCode] at hy hx
  have hmem := mem_chainPrefixMachine_of_mem hy hx
  have hle := hc (q₁ ++ q₂) x z hmem
  rw [List.length_append, hlen₁, hlen₂] at hle
  omega

/-- Chosen universal machine constant $c_{\mathrm{trans}} \in \mathbb{N}$ for the conditional
prefix-free Kolmogorov complexity triangle inequality
$K_U(x \mid z) \le K_U(x \mid y) + K_U(y \mid z) + c_{\mathrm{trans}}$. -/
noncomputable def prefixTransConst : ℕ :=
  Classical.choose exists_prefixComplexityCond_trans

/-- Conditional triangle inequality on `Computability.univPrefixMachine` with constant
`prefixTransConst`: $K_U(x \mid z) \le K_U(x \mid y) + K_U(y \mid z) + c_{\mathrm{trans}}$. -/
theorem prefixComplexityCond_le_add_trans (x y z : List Bool) :
    prefixComplexityCond x z ≤
      prefixComplexityCond x y + prefixComplexityCond y z + prefixTransConst :=
  Classical.choose_spec exists_prefixComplexityCond_trans x y z

private def echoNilMachine (p y : List Bool) : Part (List Bool) :=
  Part.ofOption (if p = [] then some y else none)

private lemma isPrefixFreeMachine_echoNilMachine : IsPrefixFreeMachine echoNilMachine := by
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      if py.1 = [] then some py.2 else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr hprim.to_comp.ofOption, fun y ↦ ?_⟩
  intro p₁ hp₁ p₂ hp₂ _
  simp only [echoNilMachine, Set.mem_ofPred_eq, Part.ofOption_dom] at hp₁ hp₂
  split_ifs at hp₁ with h₁
  · split_ifs at hp₂ with h₂
    · exact h₁.trans h₂.symm
    · simp at hp₂
  · simp at hp₁

/-- Self-conditioning upper bound for prefix-free Kolmogorov complexity: there exists a uniform
constant `c : ℕ` such that $K_U(x \mid x) \le c$ for every binary word `x`. -/
theorem exists_prefixComplexityCond_self_le :
    ∃ c : ℕ, ∀ x : List Bool, prefixComplexityCond x x ≤ c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_echoNilMachine
  refine ⟨c, fun x ↦ ?_⟩
  have hle := hc [] x x (by simp [echoNilMachine])
  simpa using hle

/-- Chosen universal machine constant $c_{\mathrm{self}} \in \mathbb{N}$ bounding self-conditioned
prefix-free Kolmogorov complexity $K_U(x \mid x) \le c_{\mathrm{self}}$. -/
noncomputable def prefixSelfConst : ℕ :=
  Classical.choose exists_prefixComplexityCond_self_le

/-- For every binary word `x`, $K_U(x \mid x) \le c_{\mathrm{self}}$. -/
theorem prefixComplexityCond_self_le (x : List Bool) :
    prefixComplexityCond x x ≤ prefixSelfConst :=
  Classical.choose_spec exists_prefixComplexityCond_self_le x

/-- Chosen universal machine constant $c_{\mathrm{drop}} \in \mathbb{N}$ bounding conditional
prefix-free complexity by unconditional complexity:
$K_U(x \mid y) \le K_U(x) + c_{\mathrm{drop}}$. -/
noncomputable def prefixDropCondConst : ℕ :=
  Classical.choose prefixComplexityCond_le_prefixComplexity

/-- For all binary words `x` and `y`, $K_U(x \mid y) \le K_U(x) + c_{\mathrm{drop}}$. -/
theorem prefixComplexityCond_le_prefixComplexity_add (x y : List Bool) :
    prefixComplexityCond x y ≤ prefixComplexity x + prefixDropCondConst :=
  Classical.choose_spec prefixComplexityCond_le_prefixComplexity x y

/-- Chosen universal machine constant $c_{\mathrm{pair}} \in \mathbb{N}$ bounding conditional
prefix-free complexity of self-delimiting pairs:
$K_U(\langle x, z \rangle_{\mathrm{sd}} \mid y) \le K_U(x \mid y) + K_U(z \mid y) +
c_{\mathrm{pair}}$. -/
noncomputable def prefixPairCondConst : ℕ :=
  Classical.choose (prefixComplexityCond_map₂_le primrec_pairStrings)

/-- For all binary words `x`, `z`, and `y`,
$K_U(\langle x, z \rangle_{\mathrm{sd}} \mid y) \le K_U(x \mid y) + K_U(z \mid y) +
c_{\mathrm{pair}}$. -/
theorem prefixComplexityCond_pairStrings_le (x z y : List Bool) :
    prefixComplexityCond (pairStrings x z) y ≤
      prefixComplexityCond x y + prefixComplexityCond z y + prefixPairCondConst :=
  Classical.choose_spec (prefixComplexityCond_map₂_le primrec_pairStrings) x z y

/-- Conditioning on a self-delimiting pair `pairStrings y z` recovers the first component `y` with
bounded conditional prefix complexity: there exists `c : ℕ` such that
$K_U(y \mid \langle y, z \rangle_{\mathrm{sd}}) \le c$ for all `y z : List Bool`. -/
theorem exists_prefixComplexityCond_fst_pairStrings_le :
    ∃ c : ℕ, ∀ y z : List Bool, prefixComplexityCond y (pairStrings y z) ≤ c := by
  have hf : Primrec (fun u : List Bool ↦ ((unpairStrings u).getD ([], [])).1) :=
    Primrec.fst.comp (Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], [])))
  obtain ⟨c, hc⟩ := prefixComplexityCond_map_le hf.to_comp
  refine ⟨prefixSelfConst + c, fun y z ↦ ?_⟩
  have h1 := hc (pairStrings y z) (pairStrings y z)
  simp only [unpairStrings_pairStrings, Option.getD_some] at h1
  have h2 := prefixComplexityCond_self_le (pairStrings y z)
  omega

/-- Chosen universal machine constant bounding $K_U(y \mid \langle y, z \rangle_{\mathrm{sd}})$. -/
noncomputable def prefixFstPairConst : ℕ :=
  Classical.choose exists_prefixComplexityCond_fst_pairStrings_le

/-- For all `y z : List Bool`,
$K_U(y \mid \langle y, z \rangle_{\mathrm{sd}}) \le c_{\mathrm{fst}}$. -/
theorem prefixComplexityCond_fst_pairStrings_le (y z : List Bool) :
    prefixComplexityCond y (pairStrings y z) ≤ prefixFstPairConst :=
  Classical.choose_spec exists_prefixComplexityCond_fst_pairStrings_le y z

/-- Conditioning on a self-delimiting pair `pairStrings y z` recovers the second component `z` with
bounded conditional prefix complexity: there exists `c : ℕ` such that
$K_U(z \mid \langle y, z \rangle_{\mathrm{sd}}) \le c$ for all `y z : List Bool`. -/
theorem exists_prefixComplexityCond_snd_pairStrings_le :
    ∃ c : ℕ, ∀ y z : List Bool, prefixComplexityCond z (pairStrings y z) ≤ c := by
  have hf : Primrec (fun u : List Bool ↦ ((unpairStrings u).getD ([], [])).2) :=
    Primrec.snd.comp (Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], [])))
  obtain ⟨c, hc⟩ := prefixComplexityCond_map_le hf.to_comp
  refine ⟨prefixSelfConst + c, fun y z ↦ ?_⟩
  have h1 := hc (pairStrings y z) (pairStrings y z)
  simp only [unpairStrings_pairStrings, Option.getD_some] at h1
  have h2 := prefixComplexityCond_self_le (pairStrings y z)
  omega

/-- Chosen universal machine constant bounding $K_U(z \mid \langle y, z \rangle_{\mathrm{sd}})$. -/
noncomputable def prefixSndPairConst : ℕ :=
  Classical.choose exists_prefixComplexityCond_snd_pairStrings_le

/-- For all `y z : List Bool`,
$K_U(z \mid \langle y, z \rangle_{\mathrm{sd}}) \le c_{\mathrm{snd}}$. -/
theorem prefixComplexityCond_snd_pairStrings_le (y z : List Bool) :
    prefixComplexityCond z (pairStrings y z) ≤ prefixSndPairConst :=
  Classical.choose_spec exists_prefixComplexityCond_snd_pairStrings_le y z

/-- Conditioning on the self-delimiting pair `pairStrings y z` is at most as complex as
conditioning on `y` alone up to a uniform additive constant: there exists `c : ℕ` such that
$K_U(x \mid \langle y, z \rangle_{\mathrm{sd}}) \le K_U(x \mid y) + c$ for all `x y z : List Bool`.
-/
theorem exists_prefixComplexityCond_pairStrings_le_left :
    ∃ c : ℕ, ∀ x y z : List Bool,
      prefixComplexityCond x (pairStrings y z) ≤ prefixComplexityCond x y + c := by
  refine ⟨prefixFstPairConst + prefixTransConst, fun x y z ↦ ?_⟩
  have htr := prefixComplexityCond_le_add_trans x y (pairStrings y z)
  have h1 := prefixComplexityCond_fst_pairStrings_le y z
  omega

/-- Conditioning on the self-delimiting pair `pairStrings y z` is at most as complex as
conditioning on `z` alone up to a uniform additive constant: there exists `c : ℕ` such that
$K_U(x \mid \langle y, z \rangle_{\mathrm{sd}}) \le K_U(x \mid z) + c$ for all `x y z : List Bool`.
-/
theorem exists_prefixComplexityCond_pairStrings_le_right :
    ∃ c : ℕ, ∀ x y z : List Bool,
      prefixComplexityCond x (pairStrings y z) ≤ prefixComplexityCond x z + c := by
  refine ⟨prefixSndPairConst + prefixTransConst, fun x y z ↦ ?_⟩
  have htr := prefixComplexityCond_le_add_trans x z (pairStrings y z)
  have h2 := prefixComplexityCond_snd_pairStrings_le y z
  omega

end ConditionalChaining

/-! ### Section 2: Prefix Algorithmic Mutual Information and Information Distance -/

section MutualInformationAndDistance

/-- Prefix algorithmic mutual information $I_K(x : y) := K_U(y) - K_U(y \mid x)$ in $\mathbb{Z}$,
measuring the reduction in prefix-free description length of `y` given `x` (matching the argument
convention of `Computability.plainMutualInfo`). -/
noncomputable def prefixMutualInfo (x y : List Bool) : ℤ :=
  (prefixComplexity y : ℤ) - (prefixComplexityCond y x : ℤ)

/-- Definitional expansion of `prefixMutualInfo`. -/
lemma prefixMutualInfo_def (x y : List Bool) :
    prefixMutualInfo x y = (prefixComplexity y : ℤ) - (prefixComplexityCond y x : ℤ) := by
  rfl

/-- Real-valued prefix algorithmic mutual information
$I_K(x : y) := K_U(y) - K_U(y \mid x) \in \mathbb{R}$. -/
noncomputable def prefixMutualInfoReal (x y : List Bool) : ℝ :=
  (prefixComplexity y : ℝ) - (prefixComplexityCond y x : ℝ)

/-- Definitional expansion of `prefixMutualInfoReal`. -/
lemma prefixMutualInfoReal_def (x y : List Bool) :
    prefixMutualInfoReal x y = (prefixComplexity y : ℝ) - (prefixComplexityCond y x : ℝ) := by
  rfl

/-- `prefixMutualInfoReal` is the real cast of `prefixMutualInfo`. -/
@[simp, grind =]
lemma cast_prefixMutualInfo (x y : List Bool) :
    ((prefixMutualInfo x y : ℤ) : ℝ) = prefixMutualInfoReal x y := by
  simp [prefixMutualInfo_def, prefixMutualInfoReal_def]

/-- Conditional prefix algorithmic mutual information
$I_K(x : y \mid z) := K_U(y \mid z) - K_U(y \mid \langle z, x \rangle_{\mathrm{sd}}) \in
\mathbb{R}$. -/
noncomputable def prefixMutualInfoCondReal (x y z : List Bool) : ℝ :=
  (prefixComplexityCond y z : ℝ) - (prefixComplexityCond y (pairStrings z x) : ℝ)

/-- Definitional expansion of `prefixMutualInfoCondReal`. -/
lemma prefixMutualInfoCondReal_def (x y z : List Bool) :
    prefixMutualInfoCondReal x y z =
      (prefixComplexityCond y z : ℝ) - (prefixComplexityCond y (pairStrings z x) : ℝ) := by
  rfl

/-- Upper bound $I_K(x : y) \le K_U(y)$ in $\mathbb{Z}$. -/
theorem prefixMutualInfo_le_prefixComplexity (x y : List Bool) :
    prefixMutualInfo x y ≤ (prefixComplexity y : ℤ) := by
  rw [prefixMutualInfo_def]; omega

/-- Upper bound $I_K(x : y) \le K_U(y)$ in $\mathbb{R}$. -/
theorem prefixMutualInfoReal_le_prefixComplexity (x y : List Bool) :
    prefixMutualInfoReal x y ≤ (prefixComplexity y : ℝ) := by
  rw [prefixMutualInfoReal_def]
  have h : (0 : ℝ) ≤ (prefixComplexityCond y x : ℝ) := Nat.cast_nonneg _
  linarith

/-- Upper bound $I_K(x : y) \le K_U(x) + c_{\mathrm{trans}}$ in $\mathbb{R}$. -/
theorem prefixMutualInfoReal_le_prefixComplexity_left (x y : List Bool) :
    prefixMutualInfoReal x y ≤ (prefixComplexity x : ℝ) + (prefixTransConst : ℝ) := by
  have htr := prefixComplexityCond_le_add_trans y x []
  simp only [prefixComplexityCond_nil] at htr
  have hcast : (prefixComplexity y : ℝ) ≤
      (prefixComplexityCond y x : ℝ) + (prefixComplexity x : ℝ) + (prefixTransConst : ℝ) := by
    exact_mod_cast htr
  rw [prefixMutualInfoReal_def]
  linarith

/-- Uniform lower bound $-c_{\mathrm{drop}} \le I_K(x : y)$ in $\mathbb{R}$. -/
theorem neg_prefixDropCondConst_le_prefixMutualInfoReal (x y : List Bool) :
    -(prefixDropCondConst : ℝ) ≤ prefixMutualInfoReal x y := by
  have hdrop : (prefixComplexityCond y x : ℝ) ≤
      (prefixComplexity y : ℝ) + (prefixDropCondConst : ℝ) := by
    exact_mod_cast prefixComplexityCond_le_prefixComplexity_add y x
  rw [prefixMutualInfoReal_def]
  linarith

/-- Self mutual information lower bound $K_U(x) - c_{\mathrm{self}} \le I_K(x : x)$. -/
theorem prefixMutualInfoReal_self_ge (x : List Bool) :
    (prefixComplexity x : ℝ) - (prefixSelfConst : ℝ) ≤ prefixMutualInfoReal x x := by
  rw [prefixMutualInfoReal_def]
  have h : (prefixComplexityCond x x : ℝ) ≤ (prefixSelfConst : ℝ) := by
    exact_mod_cast prefixComplexityCond_self_le x
  linarith

/-- Exact telescoping identity for prefix algorithmic mutual information:
$I_K(x_2 : y) = I_K(x_1 : y) + (K_U(y \mid x_1) - K_U(y \mid x_2))$. -/
theorem prefixMutualInfoReal_telescope (x₁ x₂ y : List Bool) :
    prefixMutualInfoReal x₂ y =
      prefixMutualInfoReal x₁ y +
        ((prefixComplexityCond y x₁ : ℝ) - (prefixComplexityCond y x₂ : ℝ)) := by
  simp only [prefixMutualInfoReal_def]
  ring

/-- Bennett–Gács–Li–Vitányi–Zurek algorithmic information distance on prefix-free complexity:
$E_K(x, y) := 0$ when $x = y$, and $\max(K_U(x \mid y), K_U(y \mid x))$ when $x \ne y$. -/
noncomputable def prefixInfoDist (x y : List Bool) : ℕ :=
  if x = y then 0 else max (prefixComplexityCond x y) (prefixComplexityCond y x)

/-- Definitional expansion of `prefixInfoDist`. -/
lemma prefixInfoDist_def (x y : List Bool) :
    prefixInfoDist x y =
      if x = y then 0 else max (prefixComplexityCond x y) (prefixComplexityCond y x) := by
  rfl

/-- Zero self-distance $E_K(x, x) = 0$. -/
@[simp, grind =]
lemma prefixInfoDist_self (x : List Bool) : prefixInfoDist x x = 0 := by
  simp [prefixInfoDist_def]

/-- Symmetry of algorithmic information distance: $E_K(x, y) = E_K(y, x)$. -/
theorem prefixInfoDist_comm (x y : List Bool) : prefixInfoDist x y = prefixInfoDist y x := by
  rw [prefixInfoDist_def, prefixInfoDist_def]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h', Nat.max_comm]

/-- Identity of indiscernibles for `prefixInfoDist`: $E_K(x, y) = 0 \iff x = y$. -/
@[simp, grind =]
theorem prefixInfoDist_eq_zero_iff (x y : List Bool) : prefixInfoDist x y = 0 ↔ x = y := by
  rw [prefixInfoDist_def]
  constructor
  · intro h
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    have h1 := one_le_prefixComplexityCond x y
    omega
  · intro h; simp [h]

/-- Conditional complexity from `y` to `x` is bounded by `prefixInfoDist x y` when `x ≠ y`. -/
theorem prefixComplexityCond_le_prefixInfoDist_of_ne {x y : List Bool} (hne : x ≠ y) :
    prefixComplexityCond x y ≤ prefixInfoDist x y := by
  rw [prefixInfoDist_def]
  simp only [hne, ↓reduceIte]
  exact le_max_left _ _

/-- Conditional complexity from `x` to `y` is bounded by `prefixInfoDist x y` when `x ≠ y`. -/
theorem prefixComplexityCond_swap_le_prefixInfoDist_of_ne {x y : List Bool} (hne : x ≠ y) :
    prefixComplexityCond y x ≤ prefixInfoDist x y := by
  rw [prefixInfoDist_def]
  simp only [hne, ↓reduceIte]
  exact le_max_right _ _

/-- Approximate triangle inequality for algorithmic information distance:
$E_K(x, z) \le E_K(x, y) + E_K(y, z) + c_{\mathrm{trans}}$. -/
theorem prefixInfoDist_le_add_trans (x y z : List Bool) :
    prefixInfoDist x z ≤ prefixInfoDist x y + prefixInfoDist y z + prefixTransConst := by
  by_cases hxz : x = z
  · simp [hxz]
  · by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hyz : y = z
      · subst hyz; simp
      · rw [prefixInfoDist_def, prefixInfoDist_def, prefixInfoDist_def]
        simp only [hxz, hxy, hyz, ↓reduceIte]
        have h1 := prefixComplexityCond_le_add_trans x y z
        have h2 := prefixComplexityCond_le_add_trans z y x
        omega

end MutualInformationAndDistance

end Computability

end
