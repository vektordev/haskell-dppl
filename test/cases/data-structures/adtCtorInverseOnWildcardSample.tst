p(Just False)=(1.0, 0.0)
p(Just True)=(0.0, 0.0)
-- Inverting `rhs94 v2` leaves v2 = Opt99 x ANY; the else arm's inversion then
-- reads v3 = rhs v2, the wildcard, and measures `Slot Normal` on it. The Slot
-- constructor's inverse passed a wildcard through its applicability guard and
-- then read `pos ANY`, which raised "Value must but be an ADT type for field
-- lookup: VAny" in the interpreter (and threw in both text backends). The
-- compiler now answers a wildcard sample of a constructor with the marginal. Found by
-- prop_Fuzz_AdmissionTotality, seed 277308; task
-- admission-totality-adt-field-lookup-on-vany-crash.
