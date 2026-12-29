-- De-duplicating an enumerated domain compares with (==), so its NaNs are never
-- merged and every + doubles them: 12.7 / 23.4 / 45.0 KB at N = 5 / 6 / 7, in
-- 0.2 / 0.8 / 7.5 s. With 3.0 for the NaN the slope stays below 1.6.
-- Docs task nan-in-an-enumerated-domain-doubles-it-per-sum.
expect-failure: growth above polynomial 2
knob: N = 4, 5, 6
metric: code-size
cap: 2000 MB
