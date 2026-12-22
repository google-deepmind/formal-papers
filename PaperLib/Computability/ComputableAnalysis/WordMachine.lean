module

public import Mathlib.Computability.Partrec
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Computability.Halting

/-!
# Prefix-Monotone Word Machines and Type-2 Stream Computability

This module develops prefix-monotone word machines and Type-2 continuity and computability on
infinite streams over discrete alphabets and Baire space $\mathbb{N}^\mathbb{N}$:

- Finite prefix extraction `prefixWord` relating finite list prefixes `<+:` to Mathlib cylinders
  `PiNat.cylinder` and word cylinders `PiNat.wordCylinder`.
- Prefix-monotone word machines `IsPrefixMonotone` and the induced partial stream operator
  `evalWordMachine`, together with domain, evaluation, word-cylinder membership, and monadic
  composition laws (`IsPrefixMonotone.evalWordMachine_comp`).
- Prefix-consistent coordinatewise step functions `IsPrefixConsistent` and the bounded initial
  segment combinator `wordMachineOfStep`, preserving primitive recursiveness and computability.
- Type-2 continuous (`IsType2Continuous`) and Type-2 computable (`IsType2Computable`) partial
  operators on Baire space, topological continuity on the domain subtype, cylinder modulus
  existence, preservation of computable streams, and nontrivial separation witnesses.
- Canonical Baire-space stream operations: binary interleaving (`pairStream`, `fstStream`,
  `sndStream`), countable Cantor tupling (`tupleStream`, `untupleStream`), and tag dispatch
  (`prependTag`, `tailStream`, `requireTag`), together with their Type-2 computability proofs.

## Main declarations

- `Computability.prefixWord`, `Computability.getD_prefixWord`,
  `Computability.computable_prefixWord`: finite prefix words of streams.
- `Computability.IsPrefixMonotone`, `Computability.IsPrefixMonotone.getElem?_eq_some`,
  `Computability.evalWordMachine`,
  `Computability.IsPrefixMonotone.mem_evalWordMachine_iff_exists_getElem?`,
  `Computability.IsPrefixMonotone.evalWordMachine_comp`: prefix-monotone word machines and their
  partial stream semantics and composition law.
- `Computability.IsPrefixConsistent`, `Computability.isPrefixConsistent_getElem?_comp`,
  `Computability.wordMachineOfStep`, `Computability.primrec_wordMachineOfStep`,
  `Computability.computable_wordMachineOfStep`: word machines synthesized from prefix-consistent
  coordinatewise step functions.
- `Computability.IsType2Continuous`, `Computability.IsType2Computable`,
  `Computability.IsType2Computable.of_req_out`, `Computability.isType2Computable_precomp`,
  `Computability.IsType2Continuous.continuous_dom`,
  `Computability.IsType2Continuous.exists_cylinder_eq_of_mem`,
  `Computability.IsType2Computable.computable_of_mem`: Type-2 stream continuity and computability.
- `Computability.pairStream`, `Computability.fstStream`, `Computability.sndStream`,
  `Computability.tupleStream`, `Computability.untupleStream`, `Computability.prependTag`,
  `Computability.tailStream`, `Computability.requireTag`: stream pairing, tupling, and tagging.
-/

public section

namespace Computability

/-! ### Finite prefixes of infinite streams -/

section PrefixWord

variable {α : Type*}

/-- The finite prefix word $(p(0), \dots, p(n-1))$ of length $n$ extracted from a stream
$p : \mathbb{N} \to \alpha$. -/
def prefixWord (p : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n ↦ p i

/-- Definitional equality for `prefixWord`. -/
theorem prefixWord_def (p : ℕ → α) (n : ℕ) :
    prefixWord p n = List.ofFn fun i : Fin n ↦ p i := by rfl

/-- The length-zero prefix of any stream is the empty word. -/
@[simp, grind =]
theorem prefixWord_zero (p : ℕ → α) : prefixWord p 0 = [] := by simp [prefixWord]

/-- Extending the prefix length by one appends the next stream symbol. -/
theorem prefixWord_succ (p : ℕ → α) (n : ℕ) :
    prefixWord p (n + 1) = prefixWord p n ++ [p n] := by
  rw [prefixWord, List.ofFn_succ']
  simp [prefixWord]

/-- The length of `prefixWord p n` is `n`. -/
@[simp, grind =]
theorem length_prefixWord (p : ℕ → α) (n : ℕ) : (prefixWord p n).length = n := by
  simp [prefixWord]

/-- Indexing into `prefixWord p n` at position $i < n$ returns $p(i)$. -/
@[simp, grind =]
theorem getElem_prefixWord (p : ℕ → α) (n i : ℕ) (h : i < (prefixWord p n).length) :
    (prefixWord p n)[i] = p i := by simp [prefixWord]

/-- Default-valued indexing into `prefixWord p n` at position $i < n$ returns $p(i)$. -/
theorem getD_prefixWord (p : ℕ → α) {n i : ℕ} (hi : i < n) (d : α) :
    (prefixWord p n).getD i d = p i := by
  have hi' : i < (prefixWord p n).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    getElem_prefixWord]

/-- Among prefixes of the same stream, the prefix order `<+:` coincides with `≤` on lengths. -/
@[simp]
theorem prefixWord_isPrefix_iff {p : ℕ → α} {m n : ℕ} :
    prefixWord p m <+: prefixWord p n ↔ m ≤ n := by
  refine ⟨fun h ↦ by simpa using h.length_le, fun h ↦ ?_⟩
  rw [List.prefix_iff_eq_take]
  exact List.ext_getElem (by simp [h]) fun i _ _ ↦ by simp

/-- Two streams share the same length-$n$ prefix word if and only if one lies in the length-$n$
cylinder around the other. -/
theorem prefixWord_eq_iff_cylinder {p q : ℕ → α} {n : ℕ} :
    prefixWord p n = prefixWord q n ↔ q ∈ PiNat.cylinder p n := by
  rw [PiNat.mem_cylinder_iff, List.ext_getElem_iff]
  simp [eq_comm]

/-- A stream $p$ lies in the word cylinder of $w$ if and only if $w$ is a prefix of the prefix
word of $p$ of length $|w|$. -/
theorem mem_wordCylinder_iff_isPrefix_prefixWord {p : ℕ → α} {w : List α} :
    p ∈ PiNat.wordCylinder w ↔ w <+: prefixWord p w.length := by
  rw [PiNat.mem_wordCylinder_iff]
  refine ⟨fun h ↦ ?_, fun h i hi ↦ by simpa using (h.getElem hi).symm⟩
  rw [List.prefix_iff_eq_take]
  exact List.ext_getElem (by simp) fun i hi₁ _ ↦ by simp [h i hi₁]

/-- If a stream $p$ lies in `PiNat.wordCylinder w` and $|w| \le n$, then $w$ is a prefix of
`prefixWord p n`. -/
theorem isPrefix_prefixWord_of_mem_wordCylinder {p : ℕ → α} {w : List α} {n : ℕ}
    (hp : p ∈ PiNat.wordCylinder w) (hn : w.length ≤ n) :
    w <+: prefixWord p n :=
  (mem_wordCylinder_iff_isPrefix_prefixWord.mp hp).trans (prefixWord_isPrefix_iff.mpr hn)

private theorem computable_map_range {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → ℕ} {g : β → ℕ → γ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun b ↦ (List.range (f b)).map (g b) := by
  have hrec : Computable fun b ↦
      Nat.rec (motive := fun _ ↦ List γ) ([] : List γ) (fun y IH ↦ IH ++ [g b y]) (f b) :=
    Computable.nat_rec hf (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine hrec.of_eq fun b ↦ ?_
  induction f b with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih]

/-- Extracting finite prefixes from a computable stream yields a computable sequence of words. -/
theorem computable_prefixWord [Primcodable α] {p : ℕ → α} (hp : Computable p) :
    Computable (prefixWord p) := by
  refine (computable_map_range Computable.id (hp.comp Computable.snd).to₂).of_eq fun n ↦ ?_
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

end PrefixWord

/-! ### Prefix-monotone word machines -/

section PrefixMonotone

/-- A word function $\varphi : \mathrm{List}\,\alpha \to \mathrm{List}\,\beta$ is prefix-monotone
if $u \preceq v$ implies $\varphi(u) \preceq \varphi(v)$ in the prefix order on words. -/
def IsPrefixMonotone {α β : Type*} (φ : List α → List β) : Prop :=
  ∀ ⦃u v : List α⦄, u <+: v → φ u <+: φ v

/-- Definitional equality for `IsPrefixMonotone`. -/
theorem isPrefixMonotone_def {α β : Type*} (φ : List α → List β) :
    IsPrefixMonotone φ = ∀ ⦃u v : List α⦄, u <+: v → φ u <+: φ v := by rfl

/-- Unfolding equivalence for `IsPrefixMonotone`. -/
@[simp, grind =]
theorem isPrefixMonotone_iff {α β : Type*} {φ : List α → List β} :
    IsPrefixMonotone φ ↔ ∀ ⦃u v : List α⦄, u <+: v → φ u <+: φ v := Iff.rfl

/-- The identity map on words is prefix-monotone. -/
theorem IsPrefixMonotone.id {α : Type*} : IsPrefixMonotone (id : List α → List α) :=
  fun _ _ h ↦ h

/-- Any constant word map is prefix-monotone. -/
theorem IsPrefixMonotone.const {α β : Type*} (w₀ : List β) :
    IsPrefixMonotone (fun _ : List α ↦ w₀) :=
  fun _ _ _ ↦ List.prefix_refl w₀

/-- Prefix-monotone word maps are closed under function composition. -/
theorem IsPrefixMonotone.comp {α β γ : Type*} {φ₂ : List β → List γ} {φ₁ : List α → List β}
    (hφ₂ : IsPrefixMonotone φ₂) (hφ₁ : IsPrefixMonotone φ₁) :
    IsPrefixMonotone (φ₂ ∘ φ₁) :=
  fun _ _ h ↦ hφ₂ (hφ₁ h)

/-- Under a prefix-monotone word machine, output lengths along prefixes of a stream are monotone. -/
theorem IsPrefixMonotone.monotone_length_prefixWord {α β : Type*} {φ : List α → List β}
    (hφ : IsPrefixMonotone φ) (p : ℕ → α) :
    Monotone fun n ↦ (φ (prefixWord p n)).length :=
  fun _ _ hmn ↦ (hφ (prefixWord_isPrefix_iff.mpr hmn)).length_le

/-- A prefix-monotone word machine preserves every defined output coordinate along
extensions. -/
theorem IsPrefixMonotone.getElem?_eq_some {α β : Type*} {φ : List α → List β}
    (hφ : IsPrefixMonotone φ) {u v : List α} (huv : u <+: v) {k : ℕ} {b : β}
    (hb : (φ u)[k]? = some b) : (φ v)[k]? = some b := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.prefix_iff_getElem?.mp (hφ huv) k hk

/-- Positive non-vacuity witness: there exists a prefix-monotone word machine on `List ℕ`. -/
theorem exists_isPrefixMonotone_nat : ∃ φ : List ℕ → List ℕ, IsPrefixMonotone φ :=
  ⟨id, IsPrefixMonotone.id⟩

/-- Negative non-tautology witness: word reversal on `List ℕ` is not prefix-monotone. -/
theorem exists_not_isPrefixMonotone_nat : ∃ φ : List ℕ → List ℕ, ¬ IsPrefixMonotone φ := by
  refine ⟨List.reverse, fun h ↦ ?_⟩
  have hrev := h (⟨[1], rfl⟩ : ([0] : List ℕ) <+: [0, 1])
  simp at hrev

end PrefixMonotone

/-! ### Induced partial stream map `evalWordMachine` -/

section EvalWordMachine

/-- The partial stream map $(\mathbb{N} \to \alpha) \rightharpoonup (\mathbb{N} \to \beta)$ induced
by a word machine $\varphi : \mathrm{List}\,\alpha \to \mathrm{List}\,\beta$: defined at $p$ when
the outputs $\varphi(\mathrm{prefixWord}\,p\,n)$ form a prefix-coherent chain whose lengths tend to
$\infty$, taking at coordinate $k$ the $k$-th symbol of the earliest prefix output of length $> k$.
-/
noncomputable def evalWordMachine {α β : Type*} (φ : List α → List β) (p : ℕ → α) :
    Part (ℕ → β) :=
  ⟨(∀ m n, m ≤ n → φ (prefixWord p m) <+: φ (prefixWord p n)) ∧
      Filter.Tendsto (fun n ↦ (φ (prefixWord p n)).length) Filter.atTop Filter.atTop,
    fun hdom k ↦
      (φ (prefixWord p (Nat.find (hdom.2.eventually_gt_atTop k).exists)))[k]'(
        Nat.find_spec (hdom.2.eventually_gt_atTop k).exists)⟩

/-- Definitional equality for `evalWordMachine`. -/
theorem evalWordMachine_def {α β : Type*} (φ : List α → List β) (p : ℕ → α) :
    evalWordMachine φ p =
      ⟨(∀ m n, m ≤ n → φ (prefixWord p m) <+: φ (prefixWord p n)) ∧
          Filter.Tendsto (fun n ↦ (φ (prefixWord p n)).length) Filter.atTop Filter.atTop,
        fun hdom k ↦
          (φ (prefixWord p (Nat.find (hdom.2.eventually_gt_atTop k).exists)))[k]'(
            Nat.find_spec (hdom.2.eventually_gt_atTop k).exists)⟩ := by rfl

/-- For a prefix-monotone word machine, `evalWordMachine φ p` is defined if and only if the output
lengths along `prefixWord p` tend to $\infty$. -/
theorem IsPrefixMonotone.evalWordMachine_dom_iff_tendsto {α β : Type*} {φ : List α → List β}
    (hφ : IsPrefixMonotone φ) {p : ℕ → α} :
    (evalWordMachine φ p).Dom ↔
      Filter.Tendsto (fun n ↦ (φ (prefixWord p n)).length) Filter.atTop Filter.atTop := by
  simp only [evalWordMachine, and_iff_right_iff_imp]
  exact fun _ m n hmn ↦ hφ (prefixWord_isPrefix_iff.mpr hmn)

/-- For a prefix-monotone word machine, `evalWordMachine φ p` is defined if and only if the output
words along `prefixWord p` achieve arbitrarily large lengths. -/
theorem IsPrefixMonotone.evalWordMachine_dom_iff {α β : Type*} {φ : List α → List β}
    (hφ : IsPrefixMonotone φ) {p : ℕ → α} :
    (evalWordMachine φ p).Dom ↔ ∀ k : ℕ, ∃ n : ℕ, k < (φ (prefixWord p n)).length := by
  rw [hφ.evalWordMachine_dom_iff_tendsto]
  refine ⟨fun ht k ↦ (ht.eventually_gt_atTop k).exists, fun hex ↦ ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := hex b
  exact ⟨N, fun n hn ↦ (le_of_lt hN).trans (hφ.monotone_length_prefixWord p hn)⟩

/-- At any prefix length $n$ whose output has length $> k$, the $k$-th symbol of
`(evalWordMachine φ p).get hdom` agrees with `(φ (prefixWord p n))[k]`. -/
theorem IsPrefixMonotone.evalWordMachine_get_apply {α β : Type*} {φ : List α → List β}
    (hφ : IsPrefixMonotone φ) {p : ℕ → α} {hdom : (evalWordMachine φ p).Dom}
    {k n : ℕ} (h : k < (φ (prefixWord p n)).length) :
    (evalWordMachine φ p).get hdom k = (φ (prefixWord p n))[k] := by
  have hex := (hdom.2.eventually_gt_atTop k).exists
  exact (hφ (prefixWord_isPrefix_iff.mpr (Nat.find_min' hex h))).getElem (Nat.find_spec hex)

/-- A stream $q$ is the output of a prefix-monotone word machine $\varphi$ on $p$ if and only if
output lengths grow without bound and $q$ lies in the word cylinder of every finite output prefix.
-/
theorem IsPrefixMonotone.mem_evalWordMachine_iff {α β : Type*} {φ : List α → List β}
    (hφ : IsPrefixMonotone φ) {p : ℕ → α} {q : ℕ → β} :
    q ∈ evalWordMachine φ p ↔
      (∀ k : ℕ, ∃ n : ℕ, k < (φ (prefixWord p n)).length) ∧
        ∀ n : ℕ, q ∈ PiNat.wordCylinder (φ (prefixWord p n)) := by
  refine ⟨?_, fun ⟨hlen, hcyl⟩ ↦ ?_⟩
  · rintro ⟨hdom, rfl⟩
    refine ⟨hφ.evalWordMachine_dom_iff.mp hdom, fun n ↦ PiNat.mem_wordCylinder_iff.mpr ?_⟩
    exact fun k hk ↦ hφ.evalWordMachine_get_apply hk
  · have hdom : (evalWordMachine φ p).Dom := hφ.evalWordMachine_dom_iff.mpr hlen
    refine ⟨hdom, funext fun k ↦ ?_⟩
    obtain ⟨n, hn⟩ := hlen k
    rw [hφ.evalWordMachine_get_apply hn, ← PiNat.mem_wordCylinder_iff.mp (hcyl n) k hn]

/-- A stream `q` lies in `evalWordMachine φ p` for a prefix-monotone machine `φ` if and only
if every output coordinate `q k` is eventually stabilized on some finite prefix of `p`. -/
theorem IsPrefixMonotone.mem_evalWordMachine_iff_exists_getElem? {α β : Type*}
    {φ : List α → List β} (hφ : IsPrefixMonotone φ) {p : ℕ → α} {q : ℕ → β} :
    q ∈ evalWordMachine φ p ↔ ∀ k : ℕ, ∃ n : ℕ, (φ (prefixWord p n))[k]? = some (q k) := by
  rw [hφ.mem_evalWordMachine_iff]
  refine ⟨fun ⟨hlen, hcyl⟩ k ↦ ?_, fun hcoord ↦ ⟨fun k ↦ ?_, fun n ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := hlen k
    exact ⟨n, List.getElem?_eq_getElem hn ▸
      congrArg some (PiNat.mem_wordCylinder_iff.mp (hcyl n) k hn).symm⟩
  · obtain ⟨n, hn⟩ := hcoord k
    exact ⟨n, (List.getElem?_eq_some_iff.mp hn).1⟩
  · refine PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ ?_
    obtain ⟨n', hn'⟩ := hcoord k
    obtain ⟨hk', hval'⟩ := List.getElem?_eq_some_iff.mp hn'
    have hpre₁ := hφ ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_left n n'))
    have hpre₂ := hφ ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_right n n'))
    rw [← hval', hpre₂.getElem hk', (hpre₁.getElem hk).symm]

private lemma exists_eventually_eq_of_monotone_bdd {f : ℕ → ℕ} (hf : Monotone f)
    {m : ℕ} (hbdd : ∀ n, f n ≤ m) :
    ∃ N : ℕ, ∀ n, N ≤ n → f n = f N := by
  suffices ∀ d N₀, m - f N₀ ≤ d → ∃ N, N₀ ≤ N ∧ ∀ n, N ≤ n → f n = f N by
    obtain ⟨N, -, hN⟩ := this (m - f 0) 0 le_rfl
    exact ⟨N, hN⟩
  intro d
  induction d with
  | zero =>
    intro N₀ hd
    refine ⟨N₀, le_rfl, fun n hn ↦ ?_⟩
    have h1 := hf hn; have h2 := hbdd n; omega
  | succ d ih =>
    intro N₀ hd
    by_cases hconst : ∀ n, N₀ ≤ n → f n = f N₀
    · exact ⟨N₀, le_rfl, hconst⟩
    · push Not at hconst
      obtain ⟨N₁, hN₀₁, hne⟩ := hconst
      have hlt : f N₀ < f N₁ := lt_of_le_of_ne (hf hN₀₁) hne.symm
      have h2 := hbdd N₀
      obtain ⟨N, hN₁, hN⟩ := ih N₁ (by omega)
      exact ⟨N, hN₀₁.trans hN₁, hN⟩

private lemma prefixWord_eq_of_mem_wordCylinder {α : Type*} {q : ℕ → α} {w : List α}
    (hq : q ∈ PiNat.wordCylinder w) :
    prefixWord q w.length = w :=
  ((mem_wordCylinder_iff_isPrefix_prefixWord.mp hq).eq_of_length_le (by simp)).symm

/-- Composition of prefix-monotone word machines corresponds to Kleisli composition (`Part.bind`)
of their induced partial stream maps. -/
theorem IsPrefixMonotone.evalWordMachine_comp {α β γ : Type*} {φ₁ : List α → List β}
    {φ₂ : List β → List γ} (hφ₁ : IsPrefixMonotone φ₁) (hφ₂ : IsPrefixMonotone φ₂) :
    evalWordMachine (φ₂ ∘ φ₁) =
      fun p ↦ (evalWordMachine φ₁ p).bind (evalWordMachine φ₂) := by
  have hφ₂₁ : IsPrefixMonotone (φ₂ ∘ φ₁) := hφ₂.comp hφ₁
  funext p; ext r
  rw [Part.mem_bind_iff, hφ₂₁.mem_evalWordMachine_iff]
  refine ⟨fun ⟨hlen, hcyl⟩ ↦ ?_, ?_⟩
  · have hdom₁ : (evalWordMachine φ₁ p).Dom := by
      rw [hφ₁.evalWordMachine_dom_iff]
      intro m
      by_contra hnot; push Not at hnot
      obtain ⟨N, hN⟩ := exists_eventually_eq_of_monotone_bdd
        (hφ₁.monotone_length_prefixWord p) hnot
      have hbdd₂ : ∀ n, (φ₂ (φ₁ (prefixWord p n))).length ≤
          (φ₂ (φ₁ (prefixWord p N))).length := by
        intro n
        rcases le_total n N with hnN | hNn
        · exact (hφ₂₁ (prefixWord_isPrefix_iff.mpr hnN)).length_le
        · have heq : φ₁ (prefixWord p N) = φ₁ (prefixWord p n) :=
            (hφ₁ (prefixWord_isPrefix_iff.mpr hNn)).eq_of_length_le (hN n hNn).le
          simp [heq]
      obtain ⟨n, hn⟩ := hlen (φ₂ (φ₁ (prefixWord p N))).length
      exact absurd (hbdd₂ n) (not_le_of_gt hn)
    have hq_mem : (evalWordMachine φ₁ p).get hdom₁ ∈ evalWordMachine φ₁ p := Part.get_mem hdom₁
    obtain ⟨hlen₁, hcyl₁⟩ := hφ₁.mem_evalWordMachine_iff.mp hq_mem
    refine ⟨(evalWordMachine φ₁ p).get hdom₁, hq_mem, hφ₂.mem_evalWordMachine_iff.mpr ⟨?_, ?_⟩⟩
    · intro k
      obtain ⟨n, hn⟩ := hlen k
      exact ⟨(φ₁ (prefixWord p n)).length, by rwa [prefixWord_eq_of_mem_wordCylinder (hcyl₁ n)]⟩
    · intro m
      obtain ⟨n, hn⟩ := hlen₁ m
      have hpre : prefixWord ((evalWordMachine φ₁ p).get hdom₁) m <+: φ₁ (prefixWord p n) := by
        rw [← prefixWord_eq_of_mem_wordCylinder (hcyl₁ n)]
        exact prefixWord_isPrefix_iff.mpr (le_of_lt hn)
      exact (hφ₂ hpre).wordCylinder_subset (hcyl n)
  · rintro ⟨q, hq, hr⟩
    obtain ⟨hlen₁, hcyl₁⟩ := hφ₁.mem_evalWordMachine_iff.mp hq
    obtain ⟨hlen₂, hcyl₂⟩ := hφ₂.mem_evalWordMachine_iff.mp hr
    refine ⟨fun k ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hlen₂ k
      obtain ⟨n, hn⟩ := hlen₁ m
      have hpre : prefixWord q m <+: φ₁ (prefixWord p n) := by
        rw [← prefixWord_eq_of_mem_wordCylinder (hcyl₁ n)]
        exact prefixWord_isPrefix_iff.mpr (le_of_lt hn)
      exact ⟨n, lt_of_lt_of_le hm (hφ₂ hpre).length_le⟩
    · simpa [Function.comp_apply, prefixWord_eq_of_mem_wordCylinder (hcyl₁ n)] using
        hcyl₂ (φ₁ (prefixWord p n)).length

end EvalWordMachine

/-! ### Prefix-consistent step combinator `wordMachineOfStep` -/

section WordMachineOfStep

/-- A coordinatewise step function $\mathrm{step} : \mathrm{List}\,\alpha \to \mathbb{N} \to
\mathrm{Option}\,\beta$ is prefix-consistent if once a coordinate $k$ is decided as `some b` on a
word $u$, it remains `some b` on every extension $v$ of $u$. -/
def IsPrefixConsistent {α β : Type*} (step : List α → ℕ → Option β) : Prop :=
  ∀ ⦃u v : List α⦄, u <+: v → ∀ ⦃k : ℕ⦄ ⦃b : β⦄, step u k = some b → step v k = some b

/-- Definitional equality for `IsPrefixConsistent`. -/
theorem isPrefixConsistent_def {α β : Type*} (step : List α → ℕ → Option β) :
    IsPrefixConsistent step =
      ∀ ⦃u v : List α⦄, u <+: v → ∀ ⦃k : ℕ⦄ ⦃b : β⦄, step u k = some b → step v k = some b :=
  by rfl

/-- Unfolding equivalence for `IsPrefixConsistent`. -/
@[simp, grind =]
theorem isPrefixConsistent_iff {α β : Type*} {step : List α → ℕ → Option β} :
    IsPrefixConsistent step ↔
      ∀ ⦃u v : List α⦄, u <+: v → ∀ ⦃k : ℕ⦄ ⦃b : β⦄, step u k = some b → step v k = some b :=
  Iff.rfl

/-- Synthesizes a word machine $\mathrm{List}\,\alpha \to \mathrm{List}\,\beta$ from a coordinate
step function by emitting the longest contiguous prefix of coordinates $0, 1, \dots < |w|$ on which
`step w` returns `some`. -/
def wordMachineOfStep {α β : Type*} (step : List α → ℕ → Option β) (w : List α) : List β :=
  (List.range ((List.range w.length).findIdx fun k ↦ !(step w k).isSome)).filterMap (step w)

/-- Definitional equality for `wordMachineOfStep`. -/
theorem wordMachineOfStep_def {α β : Type*} (step : List α → ℕ → Option β) (w : List α) :
    wordMachineOfStep step w =
      (List.range ((List.range w.length).findIdx fun k ↦ !(step w k).isSome)).filterMap (step w) :=
  by rfl

private lemma findIdx_range_le {N : ℕ} (p : ℕ → Bool) : (List.range N).findIdx p ≤ N :=
  (List.findIdx_le_length (xs := List.range N) (p := p)).trans_eq List.length_range

private lemma filterMap_range_length_and_getElem {β : Type*} {f : ℕ → Option β} {m : ℕ}
    (hf : ∀ k < m, (f k).isSome = true) :
    ((List.range m).filterMap f).length = m ∧
      ∀ k (hk : k < ((List.range m).filterMap f).length),
        f k = some (((List.range m).filterMap f)[k]'hk) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hf m (Nat.lt_succ_self m))
    have happ : (List.range (m + 1)).filterMap f = (List.range m).filterMap f ++ [b] := by
      simp [List.range_succ, hb]
    refine ⟨by simp [happ, hlen], fun k hk ↦ ?_⟩
    have hk' : k < m + 1 := by simpa [happ, hlen] using hk
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with hlt | rfl
    · have hlt' : k < ((List.range m).filterMap f).length := by omega
      simpa [happ, List.getElem_append_left hlt'] using hget k hlt'
    · simp [happ, hlen, hb]

private lemma isSome_of_lt_findIdx_range {β : Type*} {f : ℕ → Option β} {N k : ℕ}
    (hk : k < (List.range N).findIdx fun j ↦ !(f j).isSome) : (f k).isSome = true := by
  simpa using List.not_of_lt_findIdx hk

private lemma le_findIdx_range_iff {β : Type*} {f : ℕ → Option β} {N m : ℕ} (hm : m ≤ N) :
    m ≤ ((List.range N).findIdx fun j ↦ !(f j).isSome) ↔
      ∀ k < m, (f k).isSome = true := by
  refine ⟨fun hle k hk ↦ isSome_of_lt_findIdx_range (lt_of_lt_of_le hk hle), fun hall ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hltN : ((List.range N).findIdx fun j ↦ !(f j).isSome) < (List.range N).length := by
    simp only [List.length_range]; omega
  have hfound := List.findIdx_getElem (w := hltN)
  simp only [List.getElem_range, Bool.not_eq_true'] at hfound
  have hisSome := hall _ hlt
  rw [hfound] at hisSome
  cases hisSome

private lemma length_wordMachineOfStep {α β : Type*} (step : List α → ℕ → Option β) (w : List α) :
    (wordMachineOfStep step w).length =
      (List.range w.length).findIdx fun k ↦ !(step w k).isSome :=
  (filterMap_range_length_and_getElem fun _ hk ↦ isSome_of_lt_findIdx_range hk).1

private lemma step_eq_some_getElem_wordMachineOfStep {α β : Type*} (step : List α → ℕ → Option β)
    (w : List α) {k : ℕ} (hk : k < (wordMachineOfStep step w).length) :
    step w k = some ((wordMachineOfStep step w)[k]'hk) :=
  (filterMap_range_length_and_getElem fun _ hj ↦ isSome_of_lt_findIdx_range hj).2 k hk

/-- If `step` is prefix-consistent, then `wordMachineOfStep step` is a prefix-monotone word machine.
-/
theorem IsPrefixConsistent.isPrefixMonotone_wordMachineOfStep {α β : Type*}
    {step : List α → ℕ → Option β} (hstep : IsPrefixConsistent step) :
    IsPrefixMonotone (wordMachineOfStep step) := by
  intro u v huv
  have hlen_le : (wordMachineOfStep step u).length ≤ (wordMachineOfStep step v).length := by
    rw [length_wordMachineOfStep, length_wordMachineOfStep,
      le_findIdx_range_iff ((findIdx_range_le _).trans huv.length_le)]
    intro k hk
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (isSome_of_lt_findIdx_range hk)
    rw [hstep huv hb]; rfl
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [hlen_le]) fun k hk₁ _ ↦ ?_
  have hku := step_eq_some_getElem_wordMachineOfStep step u hk₁
  have hkv := step_eq_some_getElem_wordMachineOfStep step v (lt_of_lt_of_le hk₁ hlen_le)
  rw [List.getElem_take]
  exact Option.some.inj ((hstep huv hku).symm.trans hkv)

/-- `wordMachineOfStep step` is primitive recursive whenever `step` is binary primitive recursive.
-/
theorem primrec_wordMachineOfStep {α β : Type*} [Primcodable α] [Primcodable β]
    {step : List α → ℕ → Option β} (hstep : Primrec₂ step) :
    Primrec (wordMachineOfStep step) := by
  have hidx : Primrec fun w : List α ↦ (List.range w.length).findIdx fun k ↦ !(step w k).isSome :=
    Primrec.list_findIdx (Primrec.list_range.comp Primrec.list_length)
      (Primrec.not.comp (Primrec.option_isSome.comp hstep)).to₂
  exact Primrec.listFilterMap (Primrec.list_range.comp hidx) hstep

/-- `wordMachineOfStep step` is computable whenever `step` is binary computable. -/
theorem computable_wordMachineOfStep {α β : Type*} [Primcodable α] [Primcodable β]
    {step : List α → ℕ → Option β} (hstep : Computable₂ step) :
    Computable (wordMachineOfStep step) := by
  let step0 : List (Option β) → ℕ → Option β := fun os k ↦ (os[k]?).bind id
  have hstep0 : Primrec₂ step0 := Primrec.option_bind Primrec.list_getElem? Primrec.snd.to₂
  have hvals : Computable fun w : List α ↦ (List.range w.length).map (step w) :=
    computable_map_range Computable.list_length hstep
  refine ((primrec_wordMachineOfStep hstep0).to_comp.comp hvals).of_eq fun w ↦ ?_
  dsimp only [Function.comp_apply, wordMachineOfStep]
  have hidx : ((List.range ((List.range w.length).map (step w)).length).findIdx
        fun k ↦ !(step0 ((List.range w.length).map (step w)) k).isSome) =
      (List.range w.length).findIdx fun k ↦ !(step w k).isSome := by
    rw [List.length_map, List.length_range]
    exact le_antisymm
      (List.findIdx_le_findIdx fun k hk ↦ by rw [List.mem_range] at hk; simp [step0, hk])
      (List.findIdx_le_findIdx fun k hk ↦ by rw [List.mem_range] at hk; simp [step0, hk])
  rw [hidx]
  refine List.filterMap_congr rfl fun k hk ↦ ?_
  rw [List.mem_range] at hk
  simp [step0, lt_of_lt_of_le hk (findIdx_range_le _)]

/-- Under a prefix-consistent step function, `evalWordMachine (wordMachineOfStep step) p` evaluates
to $q$ if and only if for every output coordinate $k$ some finite prefix of $p$ decides `q k`. -/
theorem IsPrefixConsistent.mem_evalWordMachine_wordMachineOfStep_iff {α β : Type*}
    {step : List α → ℕ → Option β} (hstep : IsPrefixConsistent step)
    {p : ℕ → α} {q : ℕ → β} :
    q ∈ evalWordMachine (wordMachineOfStep step) p ↔
      ∀ k : ℕ, ∃ n : ℕ, step (prefixWord p n) k = some (q k) := by
  rw [hstep.isPrefixMonotone_wordMachineOfStep.mem_evalWordMachine_iff]
  refine ⟨fun ⟨hlen, hcyl⟩ k ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hlen k
    exact ⟨n, PiNat.mem_wordCylinder_iff.mp (hcyl n) k hn ▸
      step_eq_some_getElem_wordMachineOfStep step (prefixWord p n) hn⟩
  · have hbatch : ∀ m : ℕ, ∃ N : ℕ, m ≤ N ∧
        ∀ k < m, step (prefixWord p N) k = some (q k) := by
      intro m
      induction m with
      | zero => exact ⟨0, le_rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        obtain ⟨N₁, _, hall₁⟩ := ih
        obtain ⟨N₂, hN₂⟩ := hall m
        refine ⟨max (m + 1) (max N₁ N₂), le_max_left _ _, fun k hk ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hstep (prefixWord_isPrefix_iff.mpr
            ((le_max_left N₁ N₂).trans (le_max_right _ _))) (hall₁ k hlt)
        · exact hstep (prefixWord_isPrefix_iff.mpr
            ((le_max_right N₁ N₂).trans (le_max_right _ _))) hN₂
    refine ⟨fun k ↦ ?_, fun n ↦ PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ ?_⟩
    · obtain ⟨N, hN, hallN⟩ := hbatch (k + 1)
      have hN' : k + 1 ≤ (prefixWord p N).length := by simpa using hN
      exact ⟨N, length_wordMachineOfStep step (prefixWord p N) ▸
        Nat.lt_of_succ_le ((le_findIdx_range_iff hN').mpr fun j hj ↦ by rw [hallN j hj]; rfl)⟩
    · obtain ⟨n', hn'⟩ := hall k
      have h1 := hstep (prefixWord_isPrefix_iff.mpr (le_max_left n n'))
        (step_eq_some_getElem_wordMachineOfStep step (prefixWord p n) hk)
      have h2 := hstep (prefixWord_isPrefix_iff.mpr (le_max_right n n')) hn'
      exact Option.some.inj (h2.symm.trans h1)

end WordMachineOfStep

/-! ### Type-2 continuity and Type-2 computability on Baire space -/

section Type2

/-- A partial operator $F : (\mathbb{N} \to \mathbb{N}) \rightharpoonup (\mathbb{N} \to \mathbb{N})$
on Baire space is Type-2 continuous if it is induced by some prefix-monotone word machine. -/
def IsType2Continuous (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∃ φ : List ℕ → List ℕ, IsPrefixMonotone φ ∧ F = evalWordMachine φ

/-- Definitional equality for `IsType2Continuous`. -/
theorem isType2Continuous_def (F : (ℕ → ℕ) →. (ℕ → ℕ)) :
    IsType2Continuous F = ∃ φ : List ℕ → List ℕ, IsPrefixMonotone φ ∧ F = evalWordMachine φ :=
  by rfl

/-- Unfolding equivalence for `IsType2Continuous`. -/
@[simp, grind =]
theorem isType2Continuous_iff {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsType2Continuous F ↔ ∃ φ : List ℕ → List ℕ, IsPrefixMonotone φ ∧ F = evalWordMachine φ :=
  Iff.rfl

/-- A partial operator $F : (\mathbb{N} \to \mathbb{N}) \rightharpoonup (\mathbb{N} \to \mathbb{N})$
on Baire space is Type-2 computable if it is induced by a computable prefix-monotone word machine.
-/
def IsType2Computable (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∃ φ : List ℕ → List ℕ, Computable φ ∧ IsPrefixMonotone φ ∧ F = evalWordMachine φ

/-- Definitional equality for `IsType2Computable`. -/
theorem isType2Computable_def (F : (ℕ → ℕ) →. (ℕ → ℕ)) :
    IsType2Computable F =
      ∃ φ : List ℕ → List ℕ, Computable φ ∧ IsPrefixMonotone φ ∧ F = evalWordMachine φ := by rfl

/-- Unfolding equivalence for `IsType2Computable`. -/
@[simp, grind =]
theorem isType2Computable_iff {F : (ℕ → ℕ) →. (ℕ → ℕ)} :
    IsType2Computable F ↔
      ∃ φ : List ℕ → List ℕ, Computable φ ∧ IsPrefixMonotone φ ∧ F = evalWordMachine φ := Iff.rfl

/-- Every Type-2 computable partial stream operator is Type-2 continuous. -/
theorem IsType2Computable.isType2Continuous {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Computable F) : IsType2Continuous F := by
  obtain ⟨φ, -, hmono, rfl⟩ := hF
  exact ⟨φ, hmono, rfl⟩

/-- Criterion for Type-2 continuity via a prefix-consistent coordinatewise step function. -/
theorem IsType2Continuous.of_step {F : (ℕ → ℕ) →. (ℕ → ℕ)} {step : List ℕ → ℕ → Option ℕ}
    (hstep : IsPrefixConsistent step)
    (hF : ∀ p q, q ∈ F p ↔ ∀ k : ℕ, ∃ n : ℕ, step (prefixWord p n) k = some (q k)) :
    IsType2Continuous F :=
  ⟨wordMachineOfStep step, hstep.isPrefixMonotone_wordMachineOfStep,
    PFun.ext fun p q ↦ (hF p q).trans hstep.mem_evalWordMachine_wordMachineOfStep_iff.symm⟩

/-- Criterion for Type-2 computability via a computable prefix-consistent step function. -/
theorem IsType2Computable.of_step {F : (ℕ → ℕ) →. (ℕ → ℕ)} {step : List ℕ → ℕ → Option ℕ}
    (hcomp : Computable₂ step) (hstep : IsPrefixConsistent step)
    (hF : ∀ p q, q ∈ F p ↔ ∀ k : ℕ, ∃ n : ℕ, step (prefixWord p n) k = some (q k)) :
    IsType2Computable F :=
  ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp,
    hstep.isPrefixMonotone_wordMachineOfStep,
    PFun.ext fun p q ↦ (hF p q).trans hstep.mem_evalWordMachine_wordMachineOfStep_iff.symm⟩

/-- Total stream operators determined by a computable prefix-length demand `req` and a
computable prefix-stable output map `out` are Type-2 computable. -/
theorem IsType2Computable.of_req_out
    {req out : List ℕ → ℕ → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ}
    (hreq_comp : Computable₂ req) (hout_comp : Computable₂ out)
    (hreq_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄,
      u <+: v → req u m ≤ u.length → req v m = req u m)
    (hout_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄,
      u <+: v → req u m ≤ u.length → out v m = out u m)
    (heval : ∀ (p : ℕ → ℕ) (m : ℕ), ∃ n : ℕ, req (prefixWord p n) m ≤ n ∧
      out (prefixWord p n) m = F p m) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (F p)) := by
  let step : List ℕ → ℕ → Option ℕ := fun w m ↦
    bif decide (req w m ≤ w.length) then some (out w m) else none
  have hcond : Computable fun p : List ℕ × ℕ ↦ decide (req p.1 p.2 ≤ p.1.length) :=
    Primrec.nat_le.decide.to_comp.comp hreq_comp (Computable.list_length.comp Computable.fst)
  have hcomp : Computable₂ step :=
    (Computable.cond hcond (Computable.option_some.comp hout_comp) (Computable.const none)).to₂
  have hcons : IsPrefixConsistent step := by
    intro u v huv m b hb
    dsimp only [step] at hb ⊢
    cases hdec : decide (req u m ≤ u.length)
    · simp [hdec] at hb
    · have hle : req u m ≤ u.length := of_decide_eq_true hdec
      have hle_v : req v m ≤ v.length := (hreq_pref huv hle).trans_le (hle.trans huv.length_le)
      simp only [hdec, Bool.cond_true] at hb
      simp [decide_eq_true hle_v, hout_pref huv hle, hb]
  refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  refine ⟨fun hq m ↦ ?_, fun hall m ↦ ?_⟩
  · obtain ⟨n, hle, hv⟩ := heval p m
    exact ⟨n, by simp [step, hle, hv, hq m]⟩
  · obtain ⟨n₁, hn₁⟩ := hall m
    obtain ⟨n₂, hle₂, hv₂⟩ := heval p m
    have hn₂ : step (prefixWord p n₂) m = some (F p m) := by simp [step, hle₂, hv₂]
    have h₁ := hcons (prefixWord_isPrefix_iff.mpr (le_max_left n₁ n₂)) hn₁
    have h₂ := hcons (prefixWord_isPrefix_iff.mpr (le_max_right n₁ n₂)) hn₂
    exact Option.some.inj (h₁.symm.trans h₂)

/-- The partial identity map on Baire space is Type-2 computable. -/
theorem IsType2Computable.id : IsType2Computable (PFun.id (ℕ → ℕ)) := by
  refine ⟨_root_.id, Computable.id, IsPrefixMonotone.id, PFun.ext fun p q ↦ ?_⟩
  rw [PFun.id_apply, Part.mem_some_iff, IsPrefixMonotone.id.mem_evalWordMachine_iff]
  refine ⟨?_, fun ⟨_, hcyl⟩ ↦ funext fun k ↦ ?_⟩
  · rintro rfl
    exact ⟨fun k ↦ ⟨k + 1, by simp⟩, fun n ↦ PiNat.mem_wordCylinder_iff.mpr fun i _ ↦ by simp⟩
  · simpa using PiNat.mem_wordCylinder_iff.mp (hcyl (k + 1)) k (by simp)

/-- The partial identity map on Baire space is Type-2 continuous. -/
theorem IsType2Continuous.id : IsType2Continuous (PFun.id (ℕ → ℕ)) :=
  IsType2Computable.id.isType2Continuous

/-- Any constant total stream map on Baire space is Type-2 continuous. -/
theorem IsType2Continuous.const (q₀ : ℕ → ℕ) :
    IsType2Continuous (fun _ : ℕ → ℕ ↦ Part.some q₀) := by
  refine IsType2Continuous.of_step (step := fun _ k ↦ some (q₀ k))
    (fun _ _ _ _ _ h ↦ h) fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  exact ⟨fun h k ↦ ⟨0, by simp [h k]⟩, fun h k ↦ (Option.some.inj (h k).choose_spec).symm⟩

/-- A constant total stream map on Baire space with a computable value is Type-2 computable. -/
theorem IsType2Computable.const {q₀ : ℕ → ℕ} (hq₀ : Computable q₀) :
    IsType2Computable (fun _ : ℕ → ℕ ↦ Part.some q₀) := by
  refine IsType2Computable.of_step (step := fun _ k ↦ some (q₀ k))
    (Computable.option_some.comp (hq₀.comp Computable.snd)).to₂
    (fun _ _ _ _ _ h ↦ h) fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  exact ⟨fun h k ↦ ⟨0, by simp [h k]⟩, fun h k ↦ (Option.some.inj (h k).choose_spec).symm⟩

/-- Type-2 continuous partial stream operators are closed under Kleisli composition. -/
theorem IsType2Continuous.comp {F₂ F₁ : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h₂ : IsType2Continuous F₂) (h₁ : IsType2Continuous F₁) :
    IsType2Continuous (fun p ↦ (F₁ p).bind F₂) := by
  obtain ⟨φ₂, hφ₂, rfl⟩ := h₂; obtain ⟨φ₁, hφ₁, rfl⟩ := h₁
  exact ⟨φ₂ ∘ φ₁, hφ₂.comp hφ₁, (hφ₁.evalWordMachine_comp hφ₂).symm⟩

/-- Type-2 computable partial stream operators are closed under Kleisli composition. -/
theorem IsType2Computable.comp {F₂ F₁ : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h₂ : IsType2Computable F₂) (h₁ : IsType2Computable F₁) :
    IsType2Computable (fun p ↦ (F₁ p).bind F₂) := by
  obtain ⟨φ₂, hc₂, hφ₂, rfl⟩ := h₂; obtain ⟨φ₁, hc₁, hφ₁, rfl⟩ := h₁
  exact ⟨φ₂ ∘ φ₁, hc₂.comp hc₁, hφ₂.comp hφ₁, (hφ₁.evalWordMachine_comp hφ₂).symm⟩

/-- Every Type-2 continuous partial operator restricts to a continuous map on its domain subtype
with respect to the product topology on Baire space. -/
theorem IsType2Continuous.continuous_dom {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Continuous F) :
    Continuous fun p : {p : ℕ → ℕ // (F p).Dom} ↦ (F p).get p.property := by
  obtain ⟨φ, hφ, rfl⟩ := hF
  refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨n, hn⟩ := (hφ.evalWordMachine_dom_iff.mp p.property) k
  have hopen : IsOpen (Subtype.val ⁻¹' PiNat.cylinder p.val n :
      Set {q : ℕ → ℕ // (evalWordMachine φ q).Dom}) :=
    (PiNat.isOpen_cylinder _ p.val n).preimage continuous_subtypeVal
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hopen.mem_nhds (PiNat.self_mem_cylinder p.val n)] with q hq
  have hpfx : prefixWord q.val n = prefixWord p.val n := (prefixWord_eq_iff_cylinder.mpr hq).symm
  have hnq : k < (φ (prefixWord q.val n)).length := by simpa [hpfx] using hn
  rw [hφ.evalWordMachine_get_apply hnq, hφ.evalWordMachine_get_apply hn]
  simp [hpfx]

/-- Modulus of continuity for a Type-2 continuous partial operator: if $q \in F(p)$, then for any
output length $k$ there exists an input cylinder length $m$ such that every $q' \in F(p')$ with
$p' \in \mathrm{cylinder}(p, m)$ agrees with $q$ below $k$. -/
theorem IsType2Continuous.exists_cylinder_eq_of_mem {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Continuous F) {p q : ℕ → ℕ} (hq : q ∈ F p) (k : ℕ) :
    ∃ m : ℕ, ∀ p' ∈ PiNat.cylinder p m, ∀ q' ∈ F p', ∀ i < k, q' i = q i := by
  obtain ⟨φ, hφ, rfl⟩ := hF
  obtain ⟨hlen, hcyl⟩ := hφ.mem_evalWordMachine_iff.mp hq
  obtain ⟨m, hm⟩ := hlen k
  refine ⟨m, fun p' hp' q' hq' i hi ↦ ?_⟩
  have hpfx : prefixWord p' m = prefixWord p m := (prefixWord_eq_iff_cylinder.mpr hp').symm
  have hcyl' := (hφ.mem_evalWordMachine_iff.mp hq').2 m
  rw [hpfx] at hcyl'
  have hi' : i < (φ (prefixWord p m)).length := lt_trans hi hm
  rw [PiNat.mem_wordCylinder_iff.mp hcyl' i hi', PiNat.mem_wordCylinder_iff.mp (hcyl m) i hi']

/-- Type-2 computable partial operators preserve computable streams. -/
theorem IsType2Computable.computable_of_mem {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Computable F) {p q : ℕ → ℕ} (hp : Computable p) (hq : q ∈ F p) :
    Computable q := by
  obtain ⟨φ, hcomp, -, rfl⟩ := hF
  obtain ⟨hdom, rfl⟩ := hq
  have hφp : Computable fun n ↦ φ (prefixWord p n) := hcomp.comp (computable_prefixWord hp)
  have hP_comp : ComputablePred fun kn : ℕ × ℕ ↦ kn.1 < (φ (prefixWord p kn.2)).length :=
    Computable.computablePred
      (Primrec.nat_lt.decide.to_comp.comp Computable.fst
        (Computable.list_length.comp (hφp.comp Computable.snd)))
  have hP_ex : ∀ k : ℕ, ∃ n : ℕ, k < (φ (prefixWord p n)).length :=
    fun k ↦ (hdom.2.eventually_gt_atTop k).exists
  have hfind : Computable fun k : ℕ ↦ Nat.find (hP_ex k) := Computable.find hP_comp hP_ex
  exact Computable.option_some_iff.mp
    ((Computable.list_getElem?.comp (hφp.comp hfind) Computable.id).of_eq fun k ↦
      List.getElem?_eq_getElem (Nat.find_spec (hP_ex k)))

/-- If a Type-2 computable operator converges on every constant stream `fun _ ↦ k`, its outputs on
those constant streams form a binary computable family `ψ : ℕ → ℕ → ℕ`. -/
theorem IsType2Computable.exists_computable₂_mem_const {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Computable F) (hdom : ∀ k : ℕ, (F (fun _ ↦ k)).Dom) :
    ∃ ψ : ℕ → ℕ → ℕ, Computable₂ ψ ∧ ∀ k : ℕ, ψ k ∈ F (fun _ ↦ k) := by
  obtain ⟨φ, hcomp, -, rfl⟩ := hF
  have hcp : Computable fun kn : ℕ × ℕ ↦ prefixWord (fun _ ↦ kn.1) kn.2 := by
    refine (computable_map_range Computable.snd
      (Computable.fst.comp Computable.fst).to₂).of_eq fun kn ↦ ?_
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hφcp : Computable fun kn : ℕ × ℕ ↦ φ (prefixWord (fun _ ↦ kn.1) kn.2) := hcomp.comp hcp
  have hP_comp : ComputablePred fun p : (ℕ × ℕ) × ℕ ↦
      p.1.2 < (φ (prefixWord (fun _ ↦ p.1.1) p.2)).length :=
    Computable.computablePred
      (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.list_length.comp
          (hφcp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))
  have hP_ex : ∀ km : ℕ × ℕ, ∃ n : ℕ, km.2 < (φ (prefixWord (fun _ ↦ km.1) n)).length :=
    fun km ↦ ((hdom km.1).2.eventually_gt_atTop km.2).exists
  have hfind : Computable fun km : ℕ × ℕ ↦ Nat.find (hP_ex km) := Computable.find hP_comp hP_ex
  refine ⟨fun k ↦ (evalWordMachine φ (fun _ ↦ k)).get (hdom k), ?_, fun k ↦ Part.get_mem (hdom k)⟩
  exact (Computable.option_some_iff.mp
    ((Computable.list_getElem?.comp
      (hφcp.comp ((Computable.fst.comp Computable.id).pair hfind)) Computable.snd).of_eq fun km ↦
        List.getElem?_eq_getElem (Nat.find_spec (hP_ex km)))).to₂

/-- Dispatching on the initial coordinate $p(0)$ into a binary computable family of streams
$\psi : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ is Type-2 computable. -/
theorem isType2Computable_apply_zero {ψ : ℕ → ℕ → ℕ} (hψ : Computable₂ ψ) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (ψ (p 0))) := by
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦ w.head?.map fun a ↦ ψ a k
  have hcomp : Computable₂ step :=
    (Computable.option_map (Primrec.list_head?.to_comp.comp Computable.fst)
      (hψ.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂).to₂
  have hcons : IsPrefixConsistent step := by
    rintro (_ | ⟨a, u⟩) (_ | ⟨c, v⟩) huv k b hb
    · simp [step] at hb
    · simp [step] at hb
    · rcases huv with ⟨t, ht⟩; simp at ht
    · obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp huv
      simpa [step] using hb
  refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  refine ⟨fun h k ↦ ⟨1, ?_⟩, fun hall k ↦ ?_⟩
  · simp [step, prefixWord, h k]
  · obtain ⟨n, hn⟩ := hall k
    cases n with
    | zero => simp [step] at hn
    | succ n =>
      simp only [step, prefixWord, List.ofFn_succ, List.head?_cons, Option.map_some,
        Option.some.injEq, Fin.val_zero] at hn
      exact hn.symm

/-- Positive non-vacuity witness: there exists a Type-2 computable operator on Baire space. -/
theorem exists_isType2Computable : ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F :=
  ⟨PFun.id (ℕ → ℕ), IsType2Computable.id⟩

/-- There exists a total map on Baire space whose partial lift is not Type-2 continuous. -/
theorem exists_total_not_isType2Continuous :
    ∃ f : (ℕ → ℕ) → (ℕ → ℕ), ¬ IsType2Continuous (f : (ℕ → ℕ) →. (ℕ → ℕ)) := by
  classical
  let f : (ℕ → ℕ) → (ℕ → ℕ) := fun p ↦ if ∀ n, p n = 0 then fun _ ↦ 0 else fun _ ↦ 1
  refine ⟨f, fun hF ↦ ?_⟩
  have hmem₀ : (fun _ : ℕ ↦ 0) ∈ (f : (ℕ → ℕ) →. (ℕ → ℕ)) (fun _ ↦ 0) := by simp [f]
  obtain ⟨m, hm⟩ := hF.exists_cylinder_eq_of_mem hmem₀ 1
  let p' : ℕ → ℕ := fun n ↦ if n = m then 1 else 0
  have hp' : p' ∈ PiNat.cylinder (fun _ ↦ 0) m :=
    PiNat.mem_cylinder_iff.mpr fun i hi ↦ by simp [p', ne_of_lt hi]
  have hnot : ¬ ∀ n, p' n = 0 := fun hall ↦ by have h1 := hall m; simp [p'] at h1
  have hmem' : (fun _ : ℕ ↦ 1) ∈ (f : (ℕ → ℕ) →. (ℕ → ℕ)) p' := by simp [f, hnot]
  exact one_ne_zero (hm p' hp' (fun _ ↦ 1) hmem' 0 Nat.zero_lt_one)

/-- Negative non-tautology witness: there exists an operator on Baire space that is not Type-2
continuous. -/
theorem exists_not_isType2Continuous : ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), ¬ IsType2Continuous F := by
  obtain ⟨f, hf⟩ := exists_total_not_isType2Continuous
  exact ⟨f, hf⟩

/-- Diagonal halting stream witness: there exists a stream $q : \mathbb{N} \to \mathbb{N}$ that is
not computable. -/
theorem exists_not_computable_stream : ∃ q : ℕ → ℕ, ¬ Computable q := by
  classical
  let q : ℕ → ℕ := fun n ↦
    if (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom then 1 else 0
  refine ⟨q, fun hq ↦ ComputablePred.halting_problem 0 ?_⟩
  have hdec : Computable fun c : Nat.Partrec.Code ↦ decide (q (Encodable.encode c) = 1) :=
    Primrec.eq.decide.to_comp.comp (hq.comp Computable.encode) (Computable.const 1)
  exact ComputablePred.of_eq (Computable.computablePred hdec) fun c ↦ by simp [q]

/-- There exists a total map on Baire space whose partial lift is Type-2 continuous but not Type-2
computable. -/
theorem exists_total_isType2Continuous_and_not_isType2Computable :
    ∃ f : (ℕ → ℕ) → (ℕ → ℕ),
      IsType2Continuous (f : (ℕ → ℕ) →. (ℕ → ℕ)) ∧
        ¬ IsType2Computable (f : (ℕ → ℕ) →. (ℕ → ℕ)) := by
  obtain ⟨q, hq⟩ := exists_not_computable_stream
  exact ⟨fun _ ↦ q, IsType2Continuous.const q,
    fun hF ↦ hq (hF.computable_of_mem (Computable.const 0) (Part.mem_some q))⟩

/-- Negative non-tautology witness: there exists an operator on Baire space that is not Type-2
computable. -/
theorem exists_not_isType2Computable : ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), ¬ IsType2Computable F := by
  obtain ⟨f, -, hf⟩ := exists_total_isType2Continuous_and_not_isType2Computable
  exact ⟨f, hf⟩

end Type2

/-! ### Stream pairing, countable tupling, and tag operations on `ℕ → ℕ` -/

section StreamOps

/-- Indexing a word through any coordinate reindexing map `f : ℕ → ℕ` defines a prefix-consistent
step function. -/
theorem isPrefixConsistent_getElem?_comp {α : Type*} (f : ℕ → ℕ) :
    IsPrefixConsistent (fun (w : List α) (k : ℕ) ↦ w[f k]?) := by
  intro u v huv k b hb
  obtain ⟨hku, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.prefix_iff_getElem?.mp huv (f k) hku

/-- Precomposing a stream with any computable index map `f : ℕ → ℕ` is a Type-2 computable total
operator on Baire space. -/
theorem isType2Computable_precomp {f : ℕ → ℕ} (hf : Computable f) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some fun k ↦ p (f k)) := by
  refine IsType2Computable.of_step (step := fun w k ↦ w[f k]?)
    (Computable.list_getElem?.comp Computable.fst (hf.comp Computable.snd))
    (isPrefixConsistent_getElem?_comp f) fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  refine ⟨fun h k ↦ ⟨f k + 1, ?_⟩, fun h k ↦ ?_⟩
  · have hlt : f k < (prefixWord p (f k + 1)).length := by simp
    rw [List.getElem?_eq_getElem hlt, getElem_prefixWord, h k]
  · obtain ⟨n, hn⟩ := h k
    obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp hn
    rwa [getElem_prefixWord, eq_comm] at hval

/-- Interleaves two streams $p, q : \mathbb{N} \to \mathbb{N}$ at even and odd indices:
$\mathrm{pairStream}(p, q)(2n) = p(n)$ and $\mathrm{pairStream}(p, q)(2n+1) = q(n)$. -/
def pairStream (p q : ℕ → ℕ) : ℕ → ℕ :=
  fun n ↦ bif n.bodd then q n.div2 else p n.div2

/-- Definitional equality for `pairStream`. -/
theorem pairStream_def (p q : ℕ → ℕ) :
    pairStream p q = fun n ↦ bif n.bodd then q n.div2 else p n.div2 := by rfl

/-- Pointwise evaluation formula for `pairStream`. -/
theorem pairStream_apply (p q : ℕ → ℕ) (n : ℕ) :
    pairStream p q n = bif n.bodd then q n.div2 else p n.div2 := by rfl

/-- Extracts the even-index coordinates $n \mapsto p(2n)$ of a stream $p$. -/
def fstStream (p : ℕ → ℕ) : ℕ → ℕ := fun n ↦ p (2 * n)

/-- Definitional equality for `fstStream`. -/
theorem fstStream_def (p : ℕ → ℕ) : fstStream p = fun n ↦ p (2 * n) := by rfl

/-- Extracts the odd-index coordinates $n \mapsto p(2n+1)$ of a stream $p$. -/
def sndStream (p : ℕ → ℕ) : ℕ → ℕ := fun n ↦ p (2 * n + 1)

/-- Definitional equality for `sndStream`. -/
theorem sndStream_def (p : ℕ → ℕ) : sndStream p = fun n ↦ p (2 * n + 1) := by rfl

/-- Even coordinates of `pairStream p q` recover `p`. -/
@[simp, grind =]
theorem pairStream_two_mul (p q : ℕ → ℕ) (n : ℕ) : pairStream p q (2 * n) = p n := by
  simp [pairStream, Nat.div2_val]

/-- Odd coordinates of `pairStream p q` recover `q`. -/
@[simp, grind =]
theorem pairStream_two_mul_add_one (p q : ℕ → ℕ) (n : ℕ) : pairStream p q (2 * n + 1) = q n := by
  simp [pairStream, Nat.bodd_mul, Nat.div2_val]

/-- Pointwise evaluation of `fstStream`. -/
@[simp, grind =]
theorem fstStream_apply (p : ℕ → ℕ) (n : ℕ) : fstStream p n = p (2 * n) := by rfl

/-- Pointwise evaluation of `sndStream`. -/
@[simp, grind =]
theorem sndStream_apply (p : ℕ → ℕ) (n : ℕ) : sndStream p n = p (2 * n + 1) := by rfl

/-- Projecting even coordinates of `pairStream p q` yields `p`. -/
@[simp, grind =]
theorem fstStream_pairStream (p q : ℕ → ℕ) : fstStream (pairStream p q) = p := by ext n; simp

/-- Projecting odd coordinates of `pairStream p q` yields `q`. -/
@[simp, grind =]
theorem sndStream_pairStream (p q : ℕ → ℕ) : sndStream (pairStream p q) = q := by ext n; simp

/-- Recombining even and odd projections of a stream recovers the original stream. -/
@[simp, grind =]
theorem pairStream_fstStream_sndStream (p : ℕ → ℕ) :
    pairStream (fstStream p) (sndStream p) = p := by
  ext n
  have hn := Nat.bodd_add_div2 n
  cases hb : n.bodd <;> simp only [pairStream, hb, Bool.cond_true, Bool.cond_false,
    Bool.toNat_false, Bool.toNat_true, fstStream_apply, sndStream_apply] at hn ⊢ <;>
    exact congrArg p (by omega)

/-- Binary stream pairing preserves computable streams. -/
theorem computable_pairStream {p q : ℕ → ℕ} (hp : Computable p) (hq : Computable q) :
    Computable (pairStream p q) :=
  Computable.cond Computable.nat_bodd (hq.comp Computable.nat_div2) (hp.comp Computable.nat_div2)

/-- Even-coordinate stream projection `fstStream` is Type-2 computable. -/
theorem isType2Computable_fstStream :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (fstStream p)) :=
  isType2Computable_precomp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)

/-- Odd-coordinate stream projection `sndStream` is Type-2 computable. -/
theorem isType2Computable_sndStream :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (sndStream p)) :=
  isType2Computable_precomp
    (Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))

/-- Pointwise stream pairing of two Type-2 computable partial operators is Type-2 computable. -/
theorem IsType2Computable.pair {F₁ F₂ : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h₁ : IsType2Computable F₁) (h₂ : IsType2Computable F₂) :
    IsType2Computable (fun p ↦ (F₁ p).bind fun q₁ ↦ (F₂ p).map fun q₂ ↦ pairStream q₁ q₂) := by
  obtain ⟨φ₁, hc₁, hφ₁, rfl⟩ := h₁; obtain ⟨φ₂, hc₂, hφ₂, rfl⟩ := h₂
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    bif k.bodd then (φ₂ w)[k.div2]? else (φ₁ w)[k.div2]?
  have hcomp : Computable₂ step :=
    (Computable.cond (Computable.nat_bodd.comp Computable.snd)
      (Computable.list_getElem?.comp (hc₂.comp Computable.fst)
        (Computable.nat_div2.comp Computable.snd))
      (Computable.list_getElem?.comp (hc₁.comp Computable.fst)
        (Computable.nat_div2.comp Computable.snd))).to₂
  have hcons : IsPrefixConsistent step := by
    intro u v huv k b hb
    cases hodd : k.bodd <;> simp only [step, hodd, Bool.cond_true, Bool.cond_false] at hb ⊢
    · exact hφ₁.getElem?_eq_some huv hb
    · exact hφ₂.getElem?_eq_some huv hb
  refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro ⟨q₁, hq₁, q₂, hq₂, rfl⟩ k
    cases hodd : k.bodd
    · obtain ⟨n, hn⟩ := hφ₁.mem_evalWordMachine_iff_exists_getElem?.mp hq₁ k.div2
      exact ⟨n, by simpa [step, hodd, pairStream] using hn⟩
    · obtain ⟨n, hn⟩ := hφ₂.mem_evalWordMachine_iff_exists_getElem?.mp hq₂ k.div2
      exact ⟨n, by simpa [step, hodd, pairStream] using hn⟩
  · refine ⟨fstStream q, hφ₁.mem_evalWordMachine_iff_exists_getElem?.mpr fun m ↦ ?_,
      sndStream q, hφ₂.mem_evalWordMachine_iff_exists_getElem?.mpr fun m ↦ ?_,
      pairStream_fstStream_sndStream q⟩
    · obtain ⟨n, hn⟩ := hall (2 * m)
      have hbodd : (2 * m).bodd = false := by simp [Nat.bodd_mul]
      have hdiv2 : (2 * m).div2 = m := by simp [Nat.div2_val]
      exact ⟨n, by simpa [step, hbodd, hdiv2] using hn⟩
    · obtain ⟨n, hn⟩ := hall (2 * m + 1)
      have hbodd : (2 * m + 1).bodd = true := by simp [Nat.bodd_mul]
      have hdiv2 : (2 * m + 1).div2 = m := by simp [Nat.div2_val]
      exact ⟨n, by simpa [step, hbodd, hdiv2] using hn⟩

/-- Tuples a countable family of streams $ps : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ into a
single stream via `Nat.unpair`. -/
def tupleStream (ps : ℕ → ℕ → ℕ) : ℕ → ℕ := fun idx ↦ ps idx.unpair.1 idx.unpair.2

/-- Definitional equality for `tupleStream`. -/
theorem tupleStream_def (ps : ℕ → ℕ → ℕ) :
    tupleStream ps = fun idx ↦ ps idx.unpair.1 idx.unpair.2 := by rfl

/-- Extracts the $k$-th component stream from a tupled stream via `Nat.pair`. -/
def untupleStream (p : ℕ → ℕ) (k n : ℕ) : ℕ := p (Nat.pair k n)

/-- Definitional equality for `untupleStream`. -/
theorem untupleStream_def (p : ℕ → ℕ) : untupleStream p = fun k n ↦ p (Nat.pair k n) := by rfl

/-- Pointwise evaluation of `tupleStream` via `Nat.unpair`. -/
@[simp, grind =]
theorem tupleStream_apply (ps : ℕ → ℕ → ℕ) (idx : ℕ) :
    tupleStream ps idx = ps idx.unpair.1 idx.unpair.2 := by rfl

/-- Evaluating `tupleStream ps` at `Nat.pair k n` recovers `ps k n`. -/
@[grind =]
theorem tupleStream_pair (ps : ℕ → ℕ → ℕ) (k n : ℕ) : tupleStream ps (Nat.pair k n) = ps k n := by
  simp

/-- Pointwise evaluation of `untupleStream` via `Nat.pair`. -/
@[simp, grind =]
theorem untupleStream_apply (p : ℕ → ℕ) (k n : ℕ) : untupleStream p k n = p (Nat.pair k n) :=
  by rfl

/-- Untupling `tupleStream ps` recovers the stream family `ps`. -/
@[simp, grind =]
theorem untupleStream_tupleStream (ps : ℕ → ℕ → ℕ) : untupleStream (tupleStream ps) = ps := by
  ext k n; simp

/-- Tupling `untupleStream p` recovers the stream `p`. -/
@[simp, grind =]
theorem tupleStream_untupleStream (p : ℕ → ℕ) : tupleStream (untupleStream p) = p := by
  ext idx; simp

/-- Countable tupling turns a binary computable family of streams into a computable stream. -/
theorem computable_tupleStream {ps : ℕ → ℕ → ℕ} (hps : Computable₂ ps) :
    Computable (tupleStream ps) :=
  hps.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)

/-- Extracting the $k$-th component stream via `untupleStream` is Type-2 computable. -/
theorem isType2Computable_untupleStream (k : ℕ) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (untupleStream p k)) :=
  isType2Computable_precomp (Primrec₂.natPair.to_comp.comp (Computable.const k) Computable.id)

/-- Repeating a stream across all countable coordinates (`fun p ↦ tupleStream fun _ ↦ p`) is
Type-2 computable. -/
theorem isType2Computable_diagTuple :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tupleStream fun _ ↦ p)) :=
  isType2Computable_precomp (Computable.snd.comp Computable.unpair)

/-- Prepends a single natural-number tag $i$ to the front of a stream $p$. -/
def prependTag (i : ℕ) (p : ℕ → ℕ) : ℕ → ℕ := PiNat.prependWord [i] p

/-- Definitional equality for `prependTag`. -/
theorem prependTag_def (i : ℕ) (p : ℕ → ℕ) : prependTag i p = PiNat.prependWord [i] p := by rfl

/-- Drops the initial coordinate of a stream $p$, returning $n \mapsto p(n + 1)$. -/
def tailStream (p : ℕ → ℕ) : ℕ → ℕ := fun n ↦ p (n + 1)

/-- Definitional equality for `tailStream`. -/
theorem tailStream_def (p : ℕ → ℕ) : tailStream p = fun n ↦ p (n + 1) := by rfl

/-- Partial guard asserting that the initial tag $p(0)$ equals $i$ and returning `tailStream p`. -/
def requireTag (i : ℕ) (p : ℕ → ℕ) : Part (ℕ → ℕ) :=
  if p 0 = i then Part.some (tailStream p) else Part.none

/-- Definitional equality for `requireTag`. -/
theorem requireTag_def (i : ℕ) (p : ℕ → ℕ) :
    requireTag i p = if p 0 = i then Part.some (tailStream p) else Part.none := by rfl

/-- The initial symbol of `prependTag i p` is `i`. -/
@[simp, grind =]
theorem prependTag_zero (i : ℕ) (p : ℕ → ℕ) : prependTag i p 0 = i := by
  simp [prependTag, PiNat.prependWord_apply_of_lt]

/-- At coordinate `n + 1`, `prependTag i p` evaluates to `p n`. -/
@[simp, grind =]
theorem prependTag_succ (i : ℕ) (p : ℕ → ℕ) (n : ℕ) : prependTag i p (n + 1) = p n := by
  simpa [prependTag, Nat.add_comm 1 n] using PiNat.prependWord_apply_length_add [i] p n

/-- Pointwise evaluation of `tailStream`. -/
@[simp, grind =]
theorem tailStream_apply (p : ℕ → ℕ) (n : ℕ) : tailStream p n = p (n + 1) := by rfl

/-- Taking `tailStream` after `prependTag i` recovers the stream `p`. -/
@[simp, grind =]
theorem tailStream_prependTag (i : ℕ) (p : ℕ → ℕ) : tailStream (prependTag i p) = p := by
  ext n; simp

/-- Membership in `requireTag i p` holds iff $p(0) = i$ and the output equals `tailStream p`. -/
@[simp, grind =]
theorem mem_requireTag_iff {i : ℕ} {p q : ℕ → ℕ} :
    q ∈ requireTag i p ↔ p 0 = i ∧ q = tailStream p := by
  by_cases h : p 0 = i <;> simp [requireTag, h]

/-- Evaluating `requireTag i` on `prependTag i p` returns `Part.some p`. -/
@[simp, grind =]
theorem requireTag_prependTag (i : ℕ) (p : ℕ → ℕ) :
    requireTag i (prependTag i p) = Part.some p := by simp [requireTag]

/-- Prepending a tag to a computable stream yields a computable stream. -/
theorem computable_prependTag (i : ℕ) {p : ℕ → ℕ} (hp : Computable p) :
    Computable (prependTag i p) := by
  refine (Computable.nat_casesOn Computable.id (Computable.const i)
    (hp.comp Computable.snd).to₂).of_eq fun n ↦ ?_
  cases n <;> simp

/-- Prepending a fixed tag $i$ is Type-2 computable on Baire space. -/
theorem isType2Computable_prependTag (i : ℕ) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (prependTag i p)) := by
  have hmono : IsPrefixMonotone (List.cons i) := fun _ _ h ↦ List.cons_prefix_cons.mpr ⟨rfl, h⟩
  refine ⟨List.cons i, Computable.list_cons.comp (Computable.const i) Computable.id, hmono,
    PFun.ext fun p q ↦ ?_⟩
  rw [Part.mem_some_iff, hmono.mem_evalWordMachine_iff]
  refine ⟨?_, fun ⟨_, hcyl⟩ ↦ funext fun k ↦ ?_⟩
  · rintro rfl
    refine ⟨fun k ↦ ⟨k, by simp⟩, fun n ↦ PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right, length_prefixWord] at hk
      simp
  · cases k with
    | zero => simpa using PiNat.mem_wordCylinder_iff.mp (hcyl 0) 0 (by simp)
    | succ k =>
      have hk : k + 1 < (i :: prefixWord p (k + 1)).length := by simp
      simpa using PiNat.mem_wordCylinder_iff.mp (hcyl (k + 1)) (k + 1) hk

/-- Dropping the initial stream symbol (`tailStream`) is Type-2 computable. -/
theorem isType2Computable_tailStream :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tailStream p)) :=
  isType2Computable_precomp Computable.succ

/-- Requiring initial tag $i$ and returning `tailStream` (`requireTag i`) is Type-2 computable. -/
theorem isType2Computable_requireTag (i : ℕ) : IsType2Computable (requireTag i) := by
  let φ : List ℕ → List ℕ := fun w ↦ if w.head? = some i then w.tail else []
  have hcomp : Computable φ :=
    (Primrec.ite (Primrec.eq.comp Primrec.list_head? (Primrec.const (some i)))
      Primrec.list_tail (Primrec.const [])).to_comp
  have hmono : IsPrefixMonotone φ := by
    rintro (_ | ⟨a, u⟩) (_ | ⟨b, v⟩) huv
    · simp [φ]
    · simp [φ]
    · rcases huv with ⟨t, ht⟩; simp at ht
    · obtain ⟨rfl, huv'⟩ := List.cons_prefix_cons.mp huv
      by_cases ha : a = i <;> simp [φ, ha, huv']
  refine ⟨φ, hcomp, hmono, PFun.ext fun p q ↦ ?_⟩
  rw [mem_requireTag_iff, hmono.mem_evalWordMachine_iff]
  have hpfx_succ : ∀ n : ℕ, prefixWord p (n + 1) = p 0 :: prefixWord (tailStream p) n :=
    fun n ↦ by simp [prefixWord, List.ofFn_succ, tailStream]
  by_cases hp0 : p 0 = i
  · simp only [hp0, true_and]
    refine ⟨?_, fun ⟨_, hcyl⟩ ↦ funext fun k ↦ ?_⟩
    · rintro rfl
      refine ⟨fun k ↦ ⟨k + 2, by simp [φ, hpfx_succ, hp0]⟩, fun n ↦ ?_⟩
      cases n with
      | zero => simp [φ]
      | succ n =>
        simp only [hpfx_succ, φ, List.head?_cons, hp0, ↓reduceIte, List.tail_cons]
        exact PiNat.mem_wordCylinder_iff.mpr fun k _ ↦ by simp
    · have hk : k < (φ (prefixWord p (k + 2))).length := by simp [φ, hpfx_succ, hp0]
      simpa [φ, hpfx_succ, hp0] using PiNat.mem_wordCylinder_iff.mp (hcyl (k + 2)) k hk
  · simp only [hp0, false_and, false_iff]
    rintro ⟨hlen, -⟩
    obtain ⟨n, hn⟩ := hlen 0
    cases n with
    | zero => simp [φ] at hn
    | succ n => simp [φ, hpfx_succ, hp0] at hn

end StreamOps

end Computability
