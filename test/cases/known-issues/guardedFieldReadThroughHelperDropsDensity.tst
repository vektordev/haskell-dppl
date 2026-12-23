-- A field read through a helper in the arm that tests for its constructor. Correct is
-- P(5.0) = 0.3 at dim 0 and p(0.5) = 0.7 * phi(0.5) = 0.246446 at dim 1, as inline
-- (`px o` for `pos o`). Through the helper the Normal's density is dropped, and p(5.0)
-- adds its 0.7 to the 0.3. Task structured-draw-reread-through-helper-still-drops-field.
expect-failure: wrong-result
p(5.0)=(1.0, 0.0)
p(0.5)=(0.7, 0.0)
