-- no-normalization: the sweep's mock argument is one image, not a list of them.
no-normalization
p(Just 0.5, [(2, [0.3, 0.7, 0.4, 0.6, 0.0, 1.0]), (2, [0.6, 0.4, 0.9, 0.1, 1.0, 2.0])])=(0.24644572873500964, 1.0, False)
p(Nothing, [(2, [0.3, 0.7, 0.4, 0.6, 0.0, 1.0]), (2, [0.6, 0.4, 0.9, 0.1, 1.0, 2.0])])=(0.3, 0.0, False)
p(Just ANY, [(2, [0.3, 0.7, 0.4, 0.6, 0.0, 1.0]), (2, [0.6, 0.4, 0.9, 0.1, 1.0, 2.0])])=(0.7, 0.0, False)
p(Nothing, [])=(1.0, 0.0, False)
p(Just 0.5, []) is impossible
