static class Sample
{
    static long Half(long n)
    {
        return n / 2;
    }

    static string Classify(long n)
    {
        if (Half(n) < 60)
        {
            return "small";
        }
        return Math.Abs(n) + "big";
    }
}
