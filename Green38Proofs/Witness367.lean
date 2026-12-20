/-
Copyright 2026 Tyler Wildberger.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Green38Proofs.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# 6-Kernel WHNF-Safe 367-Element Certificate in $C_7^{\boxtimes 5}$ (`Witness367.lean`)

Certifies `367 ∈ ValidCardinalities 5` from the Modal CUDA Polak–Schrijver witness
(`shift = [40, 123, 40, 123, 40]`, `|M(s)| = 327`, `|V(G_res)| = 71`,
`|E(G_res)| = 85`, `α(G_res) = 40`,
`SHA-256 = 25f89edfb98e78b7eff8fd1d20b6ac2b8df9324b6483bcbee3e8b7a70e1bacea`).

Rather than evaluating `A - A` (`134,689` `Finset` insertions) inside kernel WHNF or recursing
over a flat `367`-element list, we partition the `367` base-7 vertex codes into `23` blocks
(`block_00 .. block_22`) of `<= 16` elements each and verify all `67,161` upper-triangular
`natLtAndSep` pairs across `23` top-level `:= rfl` chunk declarations (`chunk_00 .. chunk_22`)
with peak WHNF stack depth `<= 39` across all 6 Palomar kernels.
-/

@[expose] public section

namespace Green38Proofs

/-- Extract the `k`-th base-7 digit (`k ∈ {0, 1, 2, 3, 4}`) without runtime exponentiation. -/
def digit7 (x : Nat) : Nat → Nat
  | 0 => x % 7
  | 1 => (x / 7) % 7
  | 2 => (x / 49) % 7
  | 3 => (x / 343) % 7
  | _ => (x / 2401) % 7

lemma digit7_lt_seven (x k : Nat) : digit7 x k < 7 := by
  rcases k with _ | _ | _ | _ | _ <;> exact Nat.mod_lt _ (by omega)

/-- Decode a packed base-7 natural `x < 16807` into `F7 5 = Fin 5 → ZMod 7`. -/
def decodeF75 (x : Nat) : F7 5 :=
  fun i => ((digit7 x i.1 : Nat) : ZMod 7)

/-- Encode a vector `v : F7 5` back into `[0, 16807)`. -/
def encodeF75 (v : F7 5) : Nat :=
  (v ⟨0, by omega⟩).val +
  7 * (v ⟨1, by omega⟩).val +
  49 * (v ⟨2, by omega⟩).val +
  343 * (v ⟨3, by omega⟩).val +
  2401 * (v ⟨4, by omega⟩).val

lemma fin7_val_natCast : ∀ a : Fin 7, ((a.1 : ZMod 7)).val = a.1 := by
  decide

lemma val_natCast_of_lt_seven {d : Nat} (hd : d < 7) : ((d : ZMod 7)).val = d :=
  fin7_val_natCast ⟨d, hd⟩

lemma encodeF75_decodeF75 {x : Nat} (hx : x < 16807) :
    encodeF75 (decodeF75 x) = x := by
  simp only [encodeF75, decodeF75]
  rw [val_natCast_of_lt_seven (digit7_lt_seven x 0),
      val_natCast_of_lt_seven (digit7_lt_seven x 1),
      val_natCast_of_lt_seven (digit7_lt_seven x 2),
      val_natCast_of_lt_seven (digit7_lt_seven x 3),
      val_natCast_of_lt_seven (digit7_lt_seven x 4)]
  simp only [digit7]
  omega

/-- Check whether two base-7 digits `dx, dy < 7` differ by `{2, 3, 4, 5} mod 7`. -/
def diffOk (dx dy : Nat) : Bool :=
  let d := (dx + 7 - dy) % 7
  Nat.ble 2 d && Nat.ble d 5

lemma fin7_diffOk_symm :
    ∀ a b : Fin 7, diffOk a.1 b.1 = true → diffOk b.1 a.1 = true := by
  decide

lemma fin7_diffOk_ne_small :
    ∀ a b : Fin 7, diffOk a.1 b.1 = true →
      ((a.1 : ZMod 7) - (b.1 : ZMod 7)) ≠ -1 ∧
      ((a.1 : ZMod 7) - (b.1 : ZMod 7)) ≠ 0 ∧
      ((a.1 : ZMod 7) - (b.1 : ZMod 7)) ≠ 1 := by
  decide

lemma not_mem_small_of_ne {z : ZMod 7} (hm1 : z ≠ -1) (h0 : z ≠ 0) (hp1 : z ≠ 1) :
    z ∉ ({-1, 0, 1} : Finset (ZMod 7)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hm1, h0, hp1⟩

def coordSeparated (x y k : Nat) : Bool :=
  diffOk (digit7 x k) (digit7 y k)

def natSeparated (x y : Nat) : Bool :=
  coordSeparated x y 0 || coordSeparated x y 1 || coordSeparated x y 2 ||
    coordSeparated x y 3 || coordSeparated x y 4

def natLtAndSep (x y : Nat) : Bool :=
  Nat.blt x y && natSeparated x y

lemma coordSeparated_symm {x y k : Nat} (h : coordSeparated x y k = true) :
    coordSeparated y x k = true :=
  fin7_diffOk_symm ⟨digit7 x k, digit7_lt_seven x k⟩ ⟨digit7 y k, digit7_lt_seven y k⟩ h

lemma natSeparated_symm {x y : Nat} (h : natSeparated x y = true) :
    natSeparated y x = true := by
  simp only [natSeparated, Bool.or_eq_true] at h ⊢
  rcases h with (((h0 | h1) | h2) | h3) | h4
  · exact Or.inl (Or.inl (Or.inl (Or.inl (coordSeparated_symm h0))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (coordSeparated_symm h1))))
  · exact Or.inl (Or.inl (Or.inr (coordSeparated_symm h2)))
  · exact Or.inl (Or.inr (coordSeparated_symm h3))
  · exact Or.inr (coordSeparated_symm h4)

lemma coord_not_mem_small_of_coordSeparated {x y : Nat} (i : Fin 5)
    (h : coordSeparated x y i.1 = true) :
    (decodeF75 x i - decodeF75 y i) ∉ ({-1, 0, 1} : Finset (ZMod 7)) := by
  rcases fin7_diffOk_ne_small
      ⟨digit7 x i.1, digit7_lt_seven x i.1⟩
      ⟨digit7 y i.1, digit7_lt_seven y i.1⟩ h with ⟨hm1, h0, hp1⟩
  exact not_mem_small_of_ne hm1 h0 hp1

lemma exists_fin5_not_mem_of_natSeparated {x y : Nat} (h : natSeparated x y = true) :
    ∃ i : Fin 5, (decodeF75 x i - decodeF75 y i) ∉ ({-1, 0, 1} : Finset (ZMod 7)) := by
  simp only [natSeparated, Bool.or_eq_true] at h
  rcases h with (((h0 | h1) | h2) | h3) | h4
  · exact ⟨⟨0, by omega⟩, coord_not_mem_small_of_coordSeparated ⟨0, by omega⟩ h0⟩
  · exact ⟨⟨1, by omega⟩, coord_not_mem_small_of_coordSeparated ⟨1, by omega⟩ h1⟩
  · exact ⟨⟨2, by omega⟩, coord_not_mem_small_of_coordSeparated ⟨2, by omega⟩ h2⟩
  · exact ⟨⟨3, by omega⟩, coord_not_mem_small_of_coordSeparated ⟨3, by omega⟩ h3⟩
  · exact ⟨⟨4, by omega⟩, coord_not_mem_small_of_coordSeparated ⟨4, by omega⟩ h4⟩

/-- Concatenate a 23-element list of `<= 16`-element blocks (max recursion depth 23). -/
def concatBlocks : List (List Nat) → List Nat
  | [] => []
  | b :: bs => b ++ concatBlocks bs

def sumLengths : List (List Nat) → Nat
  | [] => 0
  | b :: bs => b.length + sumLengths bs

lemma length_concatBlocks : ∀ (bs : List (List Nat)), (concatBlocks bs).length = sumLengths bs
  | [] => rfl
  | b :: bs => by simp [concatBlocks, sumLengths, length_concatBlocks bs]

def allLt16807 : List Nat → Bool
  | [] => true
  | x :: xs => Nat.blt x 16807 && allLt16807 xs

def allBlocksLt16807 : List (List Nat) → Bool
  | [] => true
  | b :: bs => allLt16807 b && allBlocksLt16807 bs

lemma forall_lt16807_of_allLt16807 :
    ∀ (l : List Nat), allLt16807 l = true → ∀ x ∈ l, x < 16807
  | [], _, _, hx => nomatch hx
  | a :: xs, h, x, hx => by
    simp only [allLt16807, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hx with rfl | hxm
    · exact h.1
    · exact forall_lt16807_of_allLt16807 xs h.2 x hxm

lemma forall_lt16807_concatBlocks :
    ∀ (bs : List (List Nat)), allBlocksLt16807 bs = true → ∀ x ∈ concatBlocks bs, x < 16807
  | [], _, _, hx => nomatch hx
  | b :: bs, h, x, hx => by
    simp only [allBlocksLt16807, Bool.and_eq_true] at h
    simp only [concatBlocks, List.mem_append] at hx
    rcases hx with hxb | hxbs
    · exact forall_lt16807_of_allLt16807 b h.1 x hxb
    · exact forall_lt16807_concatBlocks bs h.2 x hxbs

def sepFromList (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => natLtAndSep x y && sepFromList x ys

def sepFromBlocks (x : Nat) : List (List Nat) → Bool
  | [] => true
  | b :: bs => sepFromList x b && sepFromBlocks x bs

def checkHeadBlock : List Nat → List (List Nat) → Bool
  | [], _ => true
  | x :: xs, bs => sepFromList x xs && sepFromBlocks x bs && checkHeadBlock xs bs

lemma forall_of_sepFromList {x : Nat} :
    ∀ {l : List Nat}, sepFromList x l = true → ∀ y ∈ l, natLtAndSep x y = true
  | [], _, _, hy => nomatch hy
  | b :: ys, h, y, hy => by
    simp only [sepFromList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hym
    · exact h.1
    · exact forall_of_sepFromList h.2 y hym

lemma forall_of_sepFromBlocks {x : Nat} :
    ∀ {bs : List (List Nat)}, sepFromBlocks x bs = true →
      ∀ y ∈ concatBlocks bs, natLtAndSep x y = true
  | [], _, _, hy => nomatch hy
  | b :: bs, h, y, hy => by
    simp only [sepFromBlocks, Bool.and_eq_true] at h
    simp only [concatBlocks, List.mem_append] at hy
    rcases hy with hyb | hybs
    · exact forall_of_sepFromList h.1 y hyb
    · exact forall_of_sepFromBlocks h.2 y hybs

lemma pairwise_append_of_checkHeadBlock :
    ∀ (b : List Nat) (bs : List (List Nat)),
      checkHeadBlock b bs = true →
      List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks bs) →
      List.Pairwise (fun x y => natLtAndSep x y = true) (b ++ concatBlocks bs)
  | [], _, _, htail => by simpa using htail
  | x :: xs, bs, hhead, htail => by
    simp only [checkHeadBlock, Bool.and_eq_true] at hhead
    rcases hhead with ⟨⟨h_xs, h_bs⟩, h_rest⟩
    have ih := pairwise_append_of_checkHeadBlock xs bs h_rest htail
    refine List.Pairwise.cons (fun y hy => ?_) ih
    rcases List.mem_append.mp hy with hy_xs | hy_bs
    · exact forall_of_sepFromList h_xs y hy_xs
    · exact forall_of_sepFromBlocks h_bs y hy_bs

lemma nodup_map_decodeF75 :
    ∀ (l : List Nat),
      List.Pairwise (· < ·) l →
      (∀ x ∈ l, x < 16807) →
      (l.map decodeF75).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: xs, hp, hlt => by
    rcases List.pairwise_cons.mp hp with ⟨ha_lt, hxs_p⟩
    have ih := nodup_map_decodeF75 xs hxs_p (fun x hx => hlt x (List.mem_cons.mpr (Or.inr hx)))
    refine List.Pairwise.cons (fun v hv h_eq => ?_) ih
    rcases List.mem_map.mp hv with ⟨b, hb_mem, rfl⟩
    have hab_lt : a < b := ha_lt b hb_mem
    have ha16 : a < 16807 := hlt a (List.mem_cons.mpr (Or.inl rfl))
    have hb16 : b < 16807 := hlt b (List.mem_cons.mpr (Or.inr hb_mem))
    have h_enc : encodeF75 (decodeF75 a) = encodeF75 (decodeF75 b) := congrArg encodeF75 h_eq
    rw [encodeF75_decodeF75 ha16, encodeF75_decodeF75 hb16] at h_enc
    exact Nat.ne_of_lt hab_lt h_enc

lemma forall_mem_ne_of_pairwise_symm {R : Nat → Nat → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List Nat}
    (hp : List.Pairwise R l) : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y := by
  induction hp with
  | nil =>
    intro _ hx
    nomatch hx
  | @cons a xs ha _ ih =>
    intro x hx y hy hne
    rcases List.mem_cons.mp hx with hxa | hxm <;>
    rcases List.mem_cons.mp hy with hya | hym
    · exact False.elim (hne (hxa.trans hya.symm))
    · subst hxa
      exact ha y hym
    · subst hya
      exact hsym y x (ha x hxm)
    · exact ih x hxm y hym hne

def block_00 : List Nat := [45, 56, 137, 148, 215, 229, 289, 314, 373, 404, 440, 464, 525, 556, 617, 655]
def block_01 : List Nat := [700, 781, 792, 859, 873, 884, 951, 983, 1035, 1048, 1109, 1169, 1200, 1261, 1292, 1360]
def block_02 : List Nat := [1376, 1393, 1485, 1553, 1566, 1577, 1644, 1728, 1741, 1802, 1813, 1894, 1954, 1985, 2053, 2069]
def block_03 : List Nat := [2129, 2161, 2197, 2221, 2282, 2313, 2380, 2433, 2493, 2524, 2585, 2603, 2677, 2695, 2760, 2821]
def block_04 : List Nat := [2852, 2912, 2944, 3004, 3043, 3079, 3088, 3169, 3229, 3247, 3321, 3332, 3420, 3465, 3496, 3557]
def block_05 : List Nat := [3588, 3648, 3680, 3747, 3781, 3862, 3873, 3940, 4014, 4025, 4106, 4158, 4189, 4250, 4281, 4342]
def block_06 : List Nat := [4373, 4409, 4440, 4506, 4517, 4584, 4609, 4669, 4750, 4768, 4820, 4881, 4912, 4948, 4972, 5033]
def block_07 : List Nat := [5064, 5132, 5148, 5208, 5289, 5300, 5367, 5381, 5392, 5466, 5525, 5543, 5556, 5617, 5677, 5708]
def block_08 : List Nat := [5769, 5807, 5852, 5884, 5944, 6012, 6025, 6036, 6110, 6135, 6218, 6236, 6249, 6310, 6321, 6402]
def block_09 : List Nat := [6462, 6545, 6577, 6637, 6669, 6705, 6729, 6790, 6828, 6880, 6954, 6965, 7046, 7057, 7138, 7156]
def block_10 : List Nat := [7208, 7244, 7268, 7329, 7360, 7420, 7452, 7519, 7585, 7596, 7677, 7737, 7755, 7829, 7847, 7912]
def block_11 : List Nat := [7973, 8004, 8065, 8096, 8195, 8231, 8240, 8321, 8332, 8399, 8473, 8491, 8572, 8606, 8666, 8697]
def block_12 : List Nat := [8758, 8789, 8850, 8875, 8888, 8933, 9014, 9025, 9092, 9117, 9177, 9216, 9261, 9342, 9402, 9433]
def block_13 : List Nat := [9494, 9512, 9525, 9593, 9631, 9656, 9716, 9797, 9808, 9889, 9907, 9972, 10033, 10051, 10064, 10125]
def block_14 : List Nat := [10185, 10217, 10284, 10300, 10360, 10392, 10452, 10520, 10533, 10551, 10612, 10677, 10695, 10708, 10769, 10780]
def block_15 : List Nat := [10861, 10879, 10960, 10993, 11054, 11085, 11145, 11177, 11213, 11237, 11305, 11321, 11388, 11402, 11462, 11473]
def block_16 : List Nat := [11554, 11565, 11653, 11698, 11729, 11790, 11821, 11857, 11881, 11942, 11980, 12012, 12093, 12095, 12104, 12185]
def block_17 : List Nat := [12245, 12263, 12277, 12344, 12360, 12420, 12512, 12573, 12604, 12672, 12737, 12739, 12748, 12824, 12829, 12840]
def block_18 : List Nat := [12907, 12981, 12999, 13065, 13156, 13248, 13266, 13347, 13381, 13441, 13522, 13533, 13600, 13625, 13677, 13692]
def block_19 : List Nat := [13758, 13769, 13850, 13910, 13941, 14002, 14040, 14085, 14117, 14177, 14238, 14269, 14368, 14415, 14482, 14507]
def block_20 : List Nat := [14567, 14648, 14659, 14747, 14792, 14823, 14884, 14902, 14976, 15036, 15075, 15120, 15151, 15211, 15243, 15303]
def block_21 : List Nat := [15371, 15384, 15402, 15468, 15528, 15546, 15620, 15631, 15712, 15730, 15795, 15813, 15887, 15905, 15996, 16064]
def block_22 : List Nat := [16161, 16172, 16239, 16313, 16324, 16329, 16405, 16423, 16488, 16549, 16580, 16641, 16708, 16732, 16800]

def blocks_23 : List (List Nat) := []
def blocks_22 : List (List Nat) := block_22 :: blocks_23
def blocks_21 : List (List Nat) := block_21 :: blocks_22
def blocks_20 : List (List Nat) := block_20 :: blocks_21
def blocks_19 : List (List Nat) := block_19 :: blocks_20
def blocks_18 : List (List Nat) := block_18 :: blocks_19
def blocks_17 : List (List Nat) := block_17 :: blocks_18
def blocks_16 : List (List Nat) := block_16 :: blocks_17
def blocks_15 : List (List Nat) := block_15 :: blocks_16
def blocks_14 : List (List Nat) := block_14 :: blocks_15
def blocks_13 : List (List Nat) := block_13 :: blocks_14
def blocks_12 : List (List Nat) := block_12 :: blocks_13
def blocks_11 : List (List Nat) := block_11 :: blocks_12
def blocks_10 : List (List Nat) := block_10 :: blocks_11
def blocks_09 : List (List Nat) := block_09 :: blocks_10
def blocks_08 : List (List Nat) := block_08 :: blocks_09
def blocks_07 : List (List Nat) := block_07 :: blocks_08
def blocks_06 : List (List Nat) := block_06 :: blocks_07
def blocks_05 : List (List Nat) := block_05 :: blocks_06
def blocks_04 : List (List Nat) := block_04 :: blocks_05
def blocks_03 : List (List Nat) := block_03 :: blocks_04
def blocks_02 : List (List Nat) := block_02 :: blocks_03
def blocks_01 : List (List Nat) := block_01 :: blocks_02
def blocks_00 : List (List Nat) := block_00 :: blocks_01

abbrev witnessBlocks : List (List Nat) := blocks_00
def witnessCodes : List Nat := concatBlocks witnessBlocks

theorem witnessBlocks_sumLengths : sumLengths witnessBlocks = 367 := rfl
theorem witnessBlocks_allLt16807 : allBlocksLt16807 witnessBlocks = true := rfl

theorem chunk_00 : checkHeadBlock block_00 blocks_01 = true := rfl
theorem chunk_01 : checkHeadBlock block_01 blocks_02 = true := rfl
theorem chunk_02 : checkHeadBlock block_02 blocks_03 = true := rfl
theorem chunk_03 : checkHeadBlock block_03 blocks_04 = true := rfl
theorem chunk_04 : checkHeadBlock block_04 blocks_05 = true := rfl
theorem chunk_05 : checkHeadBlock block_05 blocks_06 = true := rfl
theorem chunk_06 : checkHeadBlock block_06 blocks_07 = true := rfl
theorem chunk_07 : checkHeadBlock block_07 blocks_08 = true := rfl
theorem chunk_08 : checkHeadBlock block_08 blocks_09 = true := rfl
theorem chunk_09 : checkHeadBlock block_09 blocks_10 = true := rfl
theorem chunk_10 : checkHeadBlock block_10 blocks_11 = true := rfl
theorem chunk_11 : checkHeadBlock block_11 blocks_12 = true := rfl
theorem chunk_12 : checkHeadBlock block_12 blocks_13 = true := rfl
theorem chunk_13 : checkHeadBlock block_13 blocks_14 = true := rfl
theorem chunk_14 : checkHeadBlock block_14 blocks_15 = true := rfl
theorem chunk_15 : checkHeadBlock block_15 blocks_16 = true := rfl
theorem chunk_16 : checkHeadBlock block_16 blocks_17 = true := rfl
theorem chunk_17 : checkHeadBlock block_17 blocks_18 = true := rfl
theorem chunk_18 : checkHeadBlock block_18 blocks_19 = true := rfl
theorem chunk_19 : checkHeadBlock block_19 blocks_20 = true := rfl
theorem chunk_20 : checkHeadBlock block_20 blocks_21 = true := rfl
theorem chunk_21 : checkHeadBlock block_21 blocks_22 = true := rfl
theorem chunk_22 : checkHeadBlock block_22 blocks_23 = true := rfl

lemma witnessCodes_length : witnessCodes.length = 367 := by
  unfold witnessCodes
  rw [length_concatBlocks, witnessBlocks_sumLengths]

lemma witnessCodes_pairwise_ltAndSep : List.Pairwise (fun x y => natLtAndSep x y = true) witnessCodes := by
  unfold witnessCodes witnessBlocks
  have h_23 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_23) := List.Pairwise.nil
  have h_22 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_22) := pairwise_append_of_checkHeadBlock block_22 blocks_23 chunk_22 h_23
  have h_21 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_21) := pairwise_append_of_checkHeadBlock block_21 blocks_22 chunk_21 h_22
  have h_20 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_20) := pairwise_append_of_checkHeadBlock block_20 blocks_21 chunk_20 h_21
  have h_19 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_19) := pairwise_append_of_checkHeadBlock block_19 blocks_20 chunk_19 h_20
  have h_18 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_18) := pairwise_append_of_checkHeadBlock block_18 blocks_19 chunk_18 h_19
  have h_17 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_17) := pairwise_append_of_checkHeadBlock block_17 blocks_18 chunk_17 h_18
  have h_16 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_16) := pairwise_append_of_checkHeadBlock block_16 blocks_17 chunk_16 h_17
  have h_15 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_15) := pairwise_append_of_checkHeadBlock block_15 blocks_16 chunk_15 h_16
  have h_14 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_14) := pairwise_append_of_checkHeadBlock block_14 blocks_15 chunk_14 h_15
  have h_13 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_13) := pairwise_append_of_checkHeadBlock block_13 blocks_14 chunk_13 h_14
  have h_12 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_12) := pairwise_append_of_checkHeadBlock block_12 blocks_13 chunk_12 h_13
  have h_11 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_11) := pairwise_append_of_checkHeadBlock block_11 blocks_12 chunk_11 h_12
  have h_10 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_10) := pairwise_append_of_checkHeadBlock block_10 blocks_11 chunk_10 h_11
  have h_09 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_09) := pairwise_append_of_checkHeadBlock block_09 blocks_10 chunk_09 h_10
  have h_08 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_08) := pairwise_append_of_checkHeadBlock block_08 blocks_09 chunk_08 h_09
  have h_07 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_07) := pairwise_append_of_checkHeadBlock block_07 blocks_08 chunk_07 h_08
  have h_06 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_06) := pairwise_append_of_checkHeadBlock block_06 blocks_07 chunk_06 h_07
  have h_05 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_05) := pairwise_append_of_checkHeadBlock block_05 blocks_06 chunk_05 h_06
  have h_04 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_04) := pairwise_append_of_checkHeadBlock block_04 blocks_05 chunk_04 h_05
  have h_03 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_03) := pairwise_append_of_checkHeadBlock block_03 blocks_04 chunk_03 h_04
  have h_02 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_02) := pairwise_append_of_checkHeadBlock block_02 blocks_03 chunk_02 h_03
  have h_01 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_01) := pairwise_append_of_checkHeadBlock block_01 blocks_02 chunk_01 h_02
  have h_00 : List.Pairwise (fun x y => natLtAndSep x y = true) (concatBlocks blocks_00) := pairwise_append_of_checkHeadBlock block_00 blocks_01 chunk_00 h_01
  exact h_00

lemma witnessCodes_pairwise_lt : List.Pairwise (· < ·) witnessCodes := by
  refine witnessCodes_pairwise_ltAndSep.imp (fun {x y} h => ?_)
  simp only [natLtAndSep, Bool.and_eq_true, Nat.blt_eq] at h
  exact h.1

lemma witnessCodes_pairwise_separated :
    List.Pairwise (fun x y => natSeparated x y = true) witnessCodes := by
  refine witnessCodes_pairwise_ltAndSep.imp (fun {x y} h => ?_)
  simp only [natLtAndSep, Bool.and_eq_true] at h
  exact h.2

/-- The `367`-element Polak–Schrijver independent set in `F7 5`. -/
def witnessFinset367 : Finset (F7 5) :=
  (witnessCodes.map decodeF75).toFinset

lemma witnessFinset367_card : witnessFinset367.card = 367 := by
  unfold witnessFinset367
  have hnodup : (witnessCodes.map decodeF75).Nodup :=
    nodup_map_decodeF75 witnessCodes
      witnessCodes_pairwise_lt
      (forall_lt16807_concatBlocks witnessBlocks witnessBlocks_allLt16807)
  rw [List.toFinset_card_of_nodup hnodup, List.length_map, witnessCodes_length]

lemma witnessFinset367_intersectsOnlyAtZero : IntersectsOnlyAtZero witnessFinset367 := by
  apply intersectsOnlyAtZero_of_separated
  intro u hu v hv hne
  unfold witnessFinset367 at hu hv
  rw [List.mem_toFinset, List.mem_map] at hu hv
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  have hxy_ne : x ≠ y := fun hEq => hne (congrArg decodeF75 hEq)
  have hsep : natSeparated x y = true :=
    forall_mem_ne_of_pairwise_symm (fun _ _ h => natSeparated_symm h)
      witnessCodes_pairwise_separated x hx y hy hxy_ne
  exact exists_fin5_not_mem_of_natSeparated hsep

/-- Main finite witness theorem: `367 ∈ ValidCardinalities 5`. -/
theorem card_367_mem_validCardinalities_five : 367 ∈ ValidCardinalities 5 :=
  ⟨witnessFinset367, witnessFinset367_intersectsOnlyAtZero, witnessFinset367_card⟩

end Green38Proofs
