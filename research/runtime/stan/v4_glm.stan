data {
  int<lower=1> N;
  int<lower=1> K;
  int<lower=0,upper=2> family;
  matrix[N,K] X;
  vector[N] y;
  array[N] int<lower=0> counts;
}
transformed data {
  int S = family == 0 ? 1 : 0;
}
parameters {
  vector[K] beta;
  vector[S] log_scale;
}
model {
  if (family == 0) {
    y ~ normal_id_glm(X, 0, beta, exp(log_scale[1]));
  } else if (family == 1) {
    counts ~ bernoulli_logit_glm(X, 0, beta);
  } else {
    counts ~ poisson_log_glm(X, 0, beta);
  }
}
