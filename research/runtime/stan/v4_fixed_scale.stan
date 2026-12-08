data {
  int<lower=1> N;
  int<lower=1> K;
  matrix[N,K] X;
  vector[N] y;
}
parameters {
  vector[K] beta;
}
model {
  target += -0.5 * dot_self(y - X * beta);
}
