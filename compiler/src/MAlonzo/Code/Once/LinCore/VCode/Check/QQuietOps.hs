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

module MAlonzo.Code.Once.LinCore.VCode.Check.QQuietOps where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.Base
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Bounds
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd

-- Once.LinCore.VCode.Check.QuietOps._.Sig
d_Sig_14 a0 = ()
-- Once.LinCore.VCode.Check.QuietOps._.Sig.info
d_info_20 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_20 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Check.QuietOps._.Sig.sA
d_sA_22 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_22 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Check.QuietOps._.Sig.sB
d_sB_24 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_24 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Check.QuietOps._.VCode
d_VCode_34 a0 a1 = ()
-- Once.LinCore.VCode.Check.QuietOps._.VIns
d_VIns_40 a0 a1 = ()
-- Once.LinCore.VCode.Check.QuietOps._.Edges
d_Edges_358 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_358 = erased
-- Once.LinCore.VCode.Check.QuietOps._.Writes
d_Writes_360 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Writes_360 = erased
-- Once.LinCore.VCode.Check.QuietOps._.memN
d_memN_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_364 ~v0 = du_memN_364
du_memN_364 :: Integer -> [Integer] -> Bool
du_memN_364
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342
-- Once.LinCore.VCode.Check.QuietOps._.Walk.walkQ
d_walkQ_386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkQ_386 ~v0 = du_walkQ_386
du_walkQ_386 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkQ_386
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_670
-- Once.LinCore.VCode.Check.QuietOps._.bnd
d_bnd_390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer
d_bnd_390 ~v0 = du_bnd_390
du_bnd_390 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer
du_bnd_390
  = coe MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124
-- Once.LinCore.VCode.Check.QuietOps._.on
d_on_394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Integer -> Integer
d_on_394 ~v0 = du_on_394
du_on_394 :: Bool -> Integer -> Integer
du_on_394
  = coe MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_on_118
-- Once.LinCore.VCode.Check.QuietOps.no
d_no_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> () -> AgdaAny
d_no_398 ~v0 ~v1 ~v2 = du_no_398
du_no_398 :: AgdaAny
du_no_398 = MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.QuietOps.live-any
d_live'45'any_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_live'45'any_414 = erased
-- Once.LinCore.VCode.Check.QuietOps.crossW
d_crossW_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_crossW_498 ~v0 v1 v2 v3 v4 v5 = du_crossW_498 v1 v2 v3 v4 v5
du_crossW_498 ::
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_crossW_498 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_670 (coe v0)
            (coe v1) (coe v2) (coe v3) (coe v4)))
-- Once.LinCore.VCode.Check.QuietOps.Le
d_Le_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  ()
d_Le_510 = erased
-- Once.LinCore.VCode.Check.QuietOps.on-mono
d_on'45'mono_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_on'45'mono_528 ~v0 v1 ~v2 ~v3 v4 = du_on'45'mono_528 v1 v4
du_on'45'mono_528 ::
  Bool ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_on'45'mono_528 v0 v1
  = if coe v0
      then coe v1
      else coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
-- Once.LinCore.VCode.Check.QuietOps.cross-mono
d_cross'45'mono_558 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   AgdaAny -> AgdaAny) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cross'45'mono_558 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cross'45'mono_558 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cross'45'mono_558 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   AgdaAny -> AgdaAny) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cross'45'mono_558 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v9 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v12 v13
        -> coe
             MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_'8851''45'mono'45''8804'_3322
             (coe
                MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                (coe
                   MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
             (coe
                MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_on_118
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v6
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_358
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_670 (coe v1)
                            (coe v4) (coe v5)
                            (coe
                               v1 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)) v13)
                            (coe v13)))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
                         (coe v12))))
                (coe v7))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_on_118
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v6
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_358
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_670 (coe v1)
                            (coe v4) (coe v5)
                            (coe
                               v1 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)) v13)
                            (coe v13)))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
                         (coe v12))))
                (coe v8))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v6)
                (coe
                   du_crossW_498 (coe v1) (coe v4) (coe v5)
                   (coe
                      v1 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)) v13)
                   (coe v13)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Check.Bounds.du_bnd_124 (coe v6)
                (coe
                   du_crossW_498 (coe v2) (coe v4) (coe v5)
                   (coe
                      v2 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)) v13)
                   (coe v13)))
             (coe
                du_on'45'mono_528
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v6
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_358
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_walkQ_670 (coe v1)
                            (coe v4) (coe v5)
                            (coe
                               v1 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)) v13)
                            (coe v13)))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
                         (coe v12))))
                (coe v10))
             (coe
                du_cross'45'mono_558 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6)
                (coe
                   v1 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)) v13)
                (coe
                   v2 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)) v13)
                (coe v13)
                (coe
                   v3 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)) v13
                   (coe v0 v12 v13 v11))
                (coe v0 v12 v13 v11))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v12 v13
        -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v12 v13 v14 v15 v16
        -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v12
        -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.QuietOps.Regs._.writesAt
d_writesAt_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_writesAt_690 ~v0 ~v1 v2 v3 v4 = du_writesAt_690 v2 v3 v4
du_writesAt_690 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_writesAt_690 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Check.QuietOps.Regs._.placed
d_placed_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
d_placed_700 ~v0 ~v1 ~v2 v3 ~v4 = du_placed_700 v3
du_placed_700 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) -> [Integer] -> Bool
du_placed_700 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_placed_2490
      (coe v0)
-- Once.LinCore.VCode.Check.QuietOps.Regs._.quiet
d_quiet_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quiet_702 ~v0 ~v1 ~v2 v3 ~v4 = du_quiet_702 v3
du_quiet_702 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quiet_702 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_quiet_2548 (coe v0)
-- Once.LinCore.VCode.Check.QuietOps.Regs._.quietL
d_quietL_704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_quietL_704 ~v0 ~v1 ~v2 v3 ~v4 = du_quietL_704 v3
du_quietL_704 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_quietL_704 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_quietL_2518
      (coe v0)
-- Once.LinCore.VCode.Check.QuietOps.Regs._.slots
d_slots_710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) -> [Integer] -> Integer
d_slots_710 ~v0 ~v1 ~v2 ~v3 ~v4 = du_slots_710
du_slots_710 :: (Integer -> Bool) -> [Integer] -> Integer
du_slots_710
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_slots_2480
-- Once.LinCore.VCode.Check.QuietOps.Regs.opOf
d_opOf_712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opOf_712 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_opOf_712 v5
du_opOf_712 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opOf_712 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v4 v5 v6
                  -> case coe v6 of
                       (:) v7 v8
                         -> case coe v8 of
                              []
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                                           (coe v3)))
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Check.QuietOps.Regs.absorbed
d_absorbed_724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_absorbed_724 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_absorbed_724 v3 v5 v6 v7 v8
du_absorbed_724 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_absorbed_724 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v5 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_quietL_2518
           (coe v0) (coe v1) (coe v2) (coe v3)
           (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v5))
           (coe
              MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v5)))
           (coe
              MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v5))))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe du_opOf_712 (coe v4))
-- Once.LinCore.VCode.Check.QuietOps.Regs.after-none
d_after'45'none_750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   [Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_after'45'none_750 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs._.go
d_go_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   [Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_770 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs.OpV
d_OpV_778 a0 a1 a2 a3 a4 a5 = ()
data T_OpV_778 = C_an'45'op_788 | C_no'45'op_798
-- Once.LinCore.VCode.Check.QuietOps.Regs.opV
d_opV_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> T_OpV_778
d_opV_802 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_opV_802 v5
du_opV_802 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> T_OpV_778
du_opV_802 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v3 v4 v5
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v3 v4 v5
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v3 v4 v5
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v3 v4 v5
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v3 v4 v5
               -> case coe v5 of
                    [] -> coe C_no'45'op_798
                    (:) v6 v7
                      -> case coe v7 of
                           [] -> coe C_an'45'op_788
                           (:) v8 v9 -> coe C_no'45'op_798
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v3 v4 v5
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v3 v4 v5 v6
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v3 v4 v5
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v3
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v3
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v3 v4
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v3
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v3
               -> coe C_no'45'op_798
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v3 v4 v5
               -> coe C_no'45'op_798
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe C_no'45'op_798
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe C_no'45'op_798
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe C_no'45'op_798
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe C_no'45'op_798
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.QuietOps.Regs.LitV
d_LitV_1060 a0 a1 a2 a3 a4 a5 = ()
data T_LitV_1060 = C_a'45'lit_1066 | C_no'45'lit_1080
-- Once.LinCore.VCode.Check.QuietOps.Regs.litV
d_litV_1084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  T_LitV_1060
d_litV_1084 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_litV_1084 v5
du_litV_1084 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  T_LitV_1060
du_litV_1084 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                      -> case coe v4 of
                           _ | coe geqInt (coe v4) (coe (0 :: Integer)) -> coe C_a'45'lit_1066
                           _ -> coe C_no'45'lit_1080
                    MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
                      -> coe C_no'45'lit_1080
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v2 v3 v4
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v2
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v2
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v2 v3
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v2
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v2
               -> coe C_no'45'lit_1080
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
               -> coe C_no'45'lit_1080
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_no'45'lit_1080
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.QuietOps.Regs.∧-up
d_'8743''45'up_1384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool ->
  Bool ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'up_1384 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs.∨-up
d_'8744''45'up_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Bool ->
  Bool ->
  Bool ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'up_1400 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs.slots-le
d_slots'45'le_1434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_slots'45'le_1434 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 ~v8
  = du_slots'45'le_1434 v5 v6 v7
du_slots'45'le_1434 ::
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  [Integer] -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_slots'45'le_1434 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'43''45'mono'45''8804'_3672
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_slots_2480 (coe v0)
                (coe v4))
             (coe du_one_1506 (coe v0 v3) (coe v1 v3))
             (coe du_slots'45'le_1434 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.QuietOps.Regs._.ra
d_ra_1458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  Integer ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ra_1458 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs._.hd
d_hd_1466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  Integer ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hd_1466 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs._.tlm
d_tlm_1480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  Integer ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tlm_1480 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs._._.or
d_or_1498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  Integer ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_or_1498 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs._.one
d_one_1506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  Integer ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Bool ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_one_1506 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 ~v12
  = du_one_1506 v10 v11
du_one_1506 ::
  Bool -> Bool -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_one_1506 v0 v1
  = if coe v1
      then coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      else (if coe v0
              then coe du_no_398
              else coe
                     MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                     (coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
                        (coe (0 :: Integer)) (coe (1 :: Integer))))
-- Once.LinCore.VCode.Check.QuietOps.Regs.placed-up
d_placed'45'up_1532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_placed'45'up_1532 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs._.tb
d_tb_1554 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  (Integer -> Maybe Integer) ->
  [Integer] ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tb_1554 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs.quiet-mono
d_quiet'45'mono_1578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   [Integer] ->
   [Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   AgdaAny ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_quiet'45'mono_1578 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs._.lit
d_lit_1612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   [Integer] ->
   [Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   AgdaAny ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_LitV_1060 ->
  (Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit_1612 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs._.go
d_go_1648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   [Integer] ->
   [Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   AgdaAny ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_OpV_778 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1648 = erased
-- Once.LinCore.VCode.Check.QuietOps.Regs.writes-le
d_writes'45'le_1690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_writes'45'le_1690 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_writes'45'le_1690 v2 v3 v4 v5 v6 v7
du_writes'45'le_1690 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_writes'45'le_1690 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_go_1726 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) v6
-- Once.LinCore.VCode.Check.QuietOps.Regs._.less
d_less_1708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Bool ->
  Bool ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_less_1708 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 ~v11
  = du_less_1708 v8 v9 v10
du_less_1708 ::
  Bool -> Bool -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_less_1708 v0 v1 v2
  = if coe v1
      then coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26
      else (if coe v0
              then coe du_no_398
              else coe
                     MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                     (coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
                        (coe (0 :: Integer)) (coe v2)))
-- Once.LinCore.VCode.Check.QuietOps.Regs._.go
d_go_1726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_go_1726 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8 ~v9
  = du_go_1726 v2 v3 v4 v5 v6 v7 v8
du_go_1726 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_go_1726 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v9 v10 v11
               -> coe
                    du_less_1708 (coe v3 v5 v6) (coe v4 v5 v6)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_sig'45'clob_984 (coe v1))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v9 v10 v11 v12
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v9
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v9
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v9 v10
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v9
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v9
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v9 v10 v11
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                       (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v7 v8
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v7 v8 v9 v10 v11
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v7
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.QuietOps.Regs.writes-mono
d_writes'45'mono_1864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
   [Integer] ->
   [Integer] ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
   AgdaAny ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_writes'45'mono_1864 ~v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11
                      ~v12
  = du_writes'45'mono_1864 v2 v3 v4 v5 v6 v7 v10 v11
du_writes'45'mono_1864 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] ->
  (Integer -> Bool) ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_writes'45'mono_1864 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_writes'45'le_1690 v0 v1 v2
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_quiet_2548 (coe v1)
         (coe v3) (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_quiet_2548 (coe v1)
         (coe v3) (coe v5))
      v6 v7 erased
-- Once.LinCore.VCode.Check.QuietOps.Regs.writes-most
d_writes'45'most_1890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_writes'45'most_1890 ~v0 ~v1 v2 v3 v4 v5 ~v6 v7 v8 ~v9
  = du_writes'45'most_1890 v2 v3 v4 v5 v7 v8
du_writes'45'most_1890 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_writes'45'most_1890 v0 v1 v2 v3 v4 v5
  = coe
      du_writes'45'le_1690 v0 v1 v2
      (\ v6 v7 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) v3 v4 v5
      erased
