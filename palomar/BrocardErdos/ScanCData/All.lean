module

public import BrocardErdos.ScanC
public import BrocardErdos.ScanCData.Part00
public import BrocardErdos.ScanCData.Part01
public import BrocardErdos.ScanCData.Part02
public import BrocardErdos.ScanCData.Part03
public import BrocardErdos.ScanCData.Part04
public import BrocardErdos.ScanCData.Part05
public import BrocardErdos.ScanCData.Part06
public import BrocardErdos.ScanCData.Part07
public import BrocardErdos.ScanCData.Part08
public import BrocardErdos.ScanCData.Part09
public import BrocardErdos.ScanCData.Part10
public import BrocardErdos.ScanCData.Part11
public import BrocardErdos.ScanCData.Part12
public import BrocardErdos.ScanCData.Part13
public import BrocardErdos.ScanCData.Part14
public import BrocardErdos.ScanCData.Part15
public import BrocardErdos.ScanCData.Part16
public import BrocardErdos.ScanCData.Part17
public import BrocardErdos.ScanCData.Part18
public import BrocardErdos.ScanCData.Part19

@[expose] public section

namespace ScanC

theorem base : 5040 = (7 : ℕ).factorial % M := by decide +kernel

theorem finite : ∀ i, 7 ≤ i → i < 50000 → ∀ x, i.factorial ≠ x * (x + 1) * (x + 2) := by
  have s00 := step (n' := 2507) part00 base (by norm_num)
  have s01 := step (n' := 5007) part01 s00.1 (by norm_num)
  have s02 := step (n' := 7507) part02 s01.1 (by norm_num)
  have s03 := step (n' := 10007) part03 s02.1 (by norm_num)
  have s04 := step (n' := 12507) part04 s03.1 (by norm_num)
  have s05 := step (n' := 15007) part05 s04.1 (by norm_num)
  have s06 := step (n' := 17507) part06 s05.1 (by norm_num)
  have s07 := step (n' := 20007) part07 s06.1 (by norm_num)
  have s08 := step (n' := 22507) part08 s07.1 (by norm_num)
  have s09 := step (n' := 25007) part09 s08.1 (by norm_num)
  have s10 := step (n' := 27507) part10 s09.1 (by norm_num)
  have s11 := step (n' := 30007) part11 s10.1 (by norm_num)
  have s12 := step (n' := 32507) part12 s11.1 (by norm_num)
  have s13 := step (n' := 35007) part13 s12.1 (by norm_num)
  have s14 := step (n' := 37507) part14 s13.1 (by norm_num)
  have s15 := step (n' := 40007) part15 s14.1 (by norm_num)
  have s16 := step (n' := 42507) part16 s15.1 (by norm_num)
  have s17 := step (n' := 45007) part17 s16.1 (by norm_num)
  have s18 := step (n' := 47507) part18 s17.1 (by norm_num)
  have s19 := step (n' := 50000) part19 s18.1 (by norm_num)
  intro i h1 h2
  rcases Nat.lt_or_ge i 2507 with h | h00
  · exact s00.2 i (h1) h
  rcases Nat.lt_or_ge i 5007 with h | h01
  · exact s01.2 i (h00) h
  rcases Nat.lt_or_ge i 7507 with h | h02
  · exact s02.2 i (h01) h
  rcases Nat.lt_or_ge i 10007 with h | h03
  · exact s03.2 i (h02) h
  rcases Nat.lt_or_ge i 12507 with h | h04
  · exact s04.2 i (h03) h
  rcases Nat.lt_or_ge i 15007 with h | h05
  · exact s05.2 i (h04) h
  rcases Nat.lt_or_ge i 17507 with h | h06
  · exact s06.2 i (h05) h
  rcases Nat.lt_or_ge i 20007 with h | h07
  · exact s07.2 i (h06) h
  rcases Nat.lt_or_ge i 22507 with h | h08
  · exact s08.2 i (h07) h
  rcases Nat.lt_or_ge i 25007 with h | h09
  · exact s09.2 i (h08) h
  rcases Nat.lt_or_ge i 27507 with h | h10
  · exact s10.2 i (h09) h
  rcases Nat.lt_or_ge i 30007 with h | h11
  · exact s11.2 i (h10) h
  rcases Nat.lt_or_ge i 32507 with h | h12
  · exact s12.2 i (h11) h
  rcases Nat.lt_or_ge i 35007 with h | h13
  · exact s13.2 i (h12) h
  rcases Nat.lt_or_ge i 37507 with h | h14
  · exact s14.2 i (h13) h
  rcases Nat.lt_or_ge i 40007 with h | h15
  · exact s15.2 i (h14) h
  rcases Nat.lt_or_ge i 42507 with h | h16
  · exact s16.2 i (h15) h
  rcases Nat.lt_or_ge i 45007 with h | h17
  · exact s17.2 i (h16) h
  rcases Nat.lt_or_ge i 47507 with h | h18
  · exact s18.2 i (h17) h
  exact s19.2 i (h18) h2

end ScanC
