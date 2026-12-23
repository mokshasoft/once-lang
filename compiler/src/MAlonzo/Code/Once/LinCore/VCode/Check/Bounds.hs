{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Check.Bounds where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.Base
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd

-- Once.LinCore.VCode.Check.Bounds._.VCode
d_VCode_16 a0 a1 = ()
-- Once.LinCore.VCode.Check.Bounds._.Edges
d_Edges_88 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_88 = erased
-- Once.LinCore.VCode.Check.Bounds._.Writes
d_Writes_90 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Writes_90 = erased
-- Once.LinCore.VCode.Check.Bounds._.both
d_both_92 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_both_92 ~v0 = du_both_92
du_both_92 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_both_92
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_both_958
-- Once.LinCore.VCode.Check.Bounds._.defI
d_defI_94 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_defI_94 ~v0 = du_defI_94
du_defI_94 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_defI_94
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366
-- Once.LinCore.VCode.Check.Bounds._.memN
d_memN_96 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_96 ~v0 = du_memN_96
du_memN_96 :: Integer -> [Integer] -> Bool
du_memN_96
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_340
-- Once.LinCore.VCode.Check.Bounds._.minusN
d_minusN_98 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_98 ~v0 = du_minusN_98
du_minusN_98 :: [Integer] -> [Integer] -> [Integer]
du_minusN_98
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_356
-- Once.LinCore.VCode.Check.Bounds._.put
d_put_100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_put_100 ~v0 = du_put_100
du_put_100 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_put_100
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_put_612
-- Once.LinCore.VCode.Check.Bounds._.raise
d_raise_102 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_raise_102 ~v0 = du_raise_102
du_raise_102 ::
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_raise_102
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_raise_628
-- Once.LinCore.VCode.Check.Bounds._.Walk.walkQ
d_walkQ_116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkQ_116 ~v0 = du_walkQ_116
du_walkQ_116 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkQ_116
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_668
-- Once.LinCore.VCode.Check.Bounds.on
d_on_118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Integer -> Integer
d_on_118 ~v0 v1 v2 = du_on_118 v1 v2
du_on_118 :: Bool -> Integer -> Integer
du_on_118 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0) (coe v1)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Check.Bounds.bnd
d_bnd_124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer
d_bnd_124 ~v0 v1 v2 = du_bnd_124 v1 v2
du_bnd_124 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer
du_bnd_124 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe du_on_118 (coe eqInt (coe v0) (coe v4)) (coe v5))
                    (coe du_bnd_124 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Bounds.eqb
d_eqb_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eqb_140 = erased
-- Once.LinCore.VCode.Check.Bounds.on-⊔
d_on'45''8852'_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_on'45''8852'_154 = erased
-- Once.LinCore.VCode.Check.Bounds.on-∨
d_on'45''8744'_170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Bool -> Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_on'45''8744'_170 = erased
-- Once.LinCore.VCode.Check.Bounds.on-0
d_on'45'0_182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_on'45'0_182 = erased
-- Once.LinCore.VCode.Check.Bounds.swap
d_swap_190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_swap_190 = erased
-- Once.LinCore.VCode.Check.Bounds.bnd-put
d_bnd'45'put_208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bnd'45'put_208 = erased
-- Once.LinCore.VCode.Check.Bounds._.go
d_go_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_234 = erased
-- Once.LinCore.VCode.Check.Bounds.bnd-raise
d_bnd'45'raise_254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bnd'45'raise_254 = erased
-- Once.LinCore.VCode.Check.Bounds.bnd-both
d_bnd'45'both_282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bnd'45'both_282 = erased
-- Once.LinCore.VCode.Check.Bounds._._.walkQ
d_walkQ_312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkQ_312 ~v0 v1 v2 v3 = du_walkQ_312 v1 v2 v3
du_walkQ_312 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkQ_312 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_668 (coe v0)
      (coe v1) (coe v2)
-- Once.LinCore.VCode.Check.Bounds._.bnd-walk
d_bnd'45'walk_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bnd'45'walk_322 = erased
-- Once.LinCore.VCode.Check.Bounds._._.out
d_out_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_out_336 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 = du_out_336 v1 v2 v3 v6 v7
du_out_336 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_out_336 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_356
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_668 (coe v0)
            (coe v1) (coe v2)
            (coe
               v0 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)) v4)
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_366 (coe v3))
-- Once.LinCore.VCode.Check.Bounds._._.cr
d_cr_338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_cr_338 ~v0 v1 v2 v3 ~v4 ~v5 v6 v7 = du_cr_338 v1 v2 v3 v6 v7
du_cr_338 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_cr_338 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_668 (coe v0)
            (coe v1) (coe v2)
            (coe
               v0 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)) v4)
            (coe v4)))
-- Once.LinCore.VCode.Check.Bounds._._.go
d_go_342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_342 = erased
-- Once.LinCore.VCode.Check.Bounds.Holds.ok
d_ok_356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_ok_356 ~v0 v1 v2 v3 = du_ok_356 v1 v2 v3
du_ok_356 ::
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_ok_356 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8851'__236
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)) (coe v0))
      (coe v1 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2)))
-- Once.LinCore.VCode.Check.Bounds.Holds.tb
d_tb_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tb_362 = erased
-- Once.LinCore.VCode.Check.Bounds.Holds.le
d_le_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_le_368 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_le_368 v3
du_le_368 :: Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_le_368 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
      (coe v0)
-- Once.LinCore.VCode.Check.Bounds.Holds.∧-l
d_'8743''45'l_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_380 = erased
-- Once.LinCore.VCode.Check.Bounds.Holds.∧-r
d_'8743''45'r_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_386 = erased
-- Once.LinCore.VCode.Check.Bounds.Holds.⊓-⊔
d_'8851''45''8852'_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_'8851''45''8852'_396 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_'8851''45''8852'_396 v1 v3 v4 v5 v6 v7
du_'8851''45''8852'_396 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_'8851''45''8852'_396 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_'8851''45'glb_3394
      (coe
         MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
         (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
      (coe v3)
      (coe MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v1) (coe v0))
      (coe MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v2) (coe v0))
      (coe v4) (coe v5)
-- Once.LinCore.VCode.Check.Bounds.Holds.held
d_held_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_held_414 ~v0 v1 v2 v3 ~v4 v5 = du_held_414 v1 v2 v3 v5
du_held_414 ::
  Integer ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_held_414 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    du_'8851''45''8852'_396 (coe v0)
                    (coe du_on_118 (coe eqInt (coe v3) (coe v6)) (coe v7))
                    (coe du_bnd_124 (coe v3) (coe v5)) (coe v1 v3)
                    (coe du_go_436 (coe v0) (coe v7) (coe eqInt (coe v3) (coe v6)))
                    (coe du_held_414 (coe v0) (coe v1) (coe v5) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Bounds.Holds._.go
d_go_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_go_436 ~v0 v1 ~v2 ~v3 v4 ~v5 ~v6 ~v7 v8 ~v9 = du_go_436 v1 v4 v8
du_go_436 ::
  Integer ->
  Integer -> Bool -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_go_436 v0 v1 v2
  = if coe v2
      then coe
             du_le_368
             (coe MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v1) (coe v0))
      else coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
-- Once.LinCore.VCode.Check.Bounds.Holds.holds
d_holds_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_holds_448 = erased
-- Once.LinCore.VCode.Check.Bounds.Holds._.and
d_and_468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_and_468 = erased
-- Once.LinCore.VCode.Check.Bounds.Holds._.rr
d_rr_472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rr_472 = erased
-- Once.LinCore.VCode.Check.Bounds.Holds._.here
d_here_476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (Integer -> Integer) ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_here_476 ~v0 ~v1 ~v2 v3 v4 v5 ~v6 = du_here_476 v3 v4 v5
du_here_476 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_here_476 v0 v1 v2
  = coe
      MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
      (coe
         MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
         (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
      (coe v1) (coe du_bnd_124 (coe v0) (coe v2))
