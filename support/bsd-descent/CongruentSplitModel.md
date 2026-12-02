### A first-descent test at 17

Specialize `congruent_split_model` to 17 over the rationals. The source has
nonzero c₆ and the two-isogenous target is isomorphic to E: y² = x³ − 289x.
On this target the first descent has strictly more locally soluble classes
than rational point classes, although no nonzero class starts a doubling tower.

For discriminant −68, reduction gives a ≤ floor(sqrt(68/3)) = 4.
The reduced primitive forms (a,b,c) are (1,0,17), (2,2,9), (3,−2,6),
and (3,2,6). The last two are distinct inverse classes. Thus the class
group is cyclic of order four, with 4-rank one and 8-rank zero.
In Wang's notation the two odd parts multiply to the prime 17, so d(17) = 17.
The parity criterion holds since (17−1)/4 is even.

[Wang, Theorem 1 and §2](https://arxiv.org/pdf/1511.03810) therefore gives
rank zero and Sha(E/ℚ)[2^∞] ≅ (ℤ/2)². The Kummer exact sequence gives
16 classes in the 2-Selmer group and four in the rational point image
(the curve has full rational 2-torsion). Each nonzero Sha[2] class already
fails to lift through a single doubling, since its half would have order four.

This calculation uses the published theorem outside Lean. It rules out a
universal equality for the classical first-descent counts on split targets.
A criterion restricted to classes surviving higher descent still applies in
principle. No higher-descent bound for a general target follows from this example.
