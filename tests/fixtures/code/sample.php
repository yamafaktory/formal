<?php

function half(int $n): int
{
    return intdiv($n, 2);
}

function classify(int $n): string
{
    if (half($n) < 60) {
        return "small";
    }
    return abs($n) . "big";
}
