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

module MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Properties
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.LinCore.VCode.Shape.NoArm._.BSig
d_BSig_18 a0 a1 a2 = ()
-- Once.LinCore.VCode.Shape.NoArm._.Key
d_Key_22 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Shape.NoArm._.BSig.cod
d_cod_30 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_30 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_cod_1040 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.BSig.dom
d_dom_32 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_32 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_dom_1038 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.BSig.top
d_top_34 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_top_34 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_top_1036 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ
d_Univ_68 a0 a1 a2 = ()
-- Once.LinCore.VCode.Shape.NoArm._.allK
d_allK_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_allK_72 ~v0 ~v1 ~v2 = du_allK_72
du_allK_72 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_allK_72
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
-- Once.LinCore.VCode.Shape.NoArm._.Univ.cts
d_cts_76 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_76 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ.cts⊆
d_cts'8838'_78 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_78 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ.keys
d_keys_80 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_80 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ.lct
d_lct_82 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_82 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ.nus
d_nus_84 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_84 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ.obs
d_obs_86 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_86 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ.ops
d_ops_88 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_88 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ.tys
d_tys_90 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_90 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.Univ.tys-cl
d_tys'45'cl_92 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_92 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.ArmKey
d_ArmKey_96 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Shape.NoArm._.LFree
d_LFree_98 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Shape.NoArm._.NotArm
d_NotArm_100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_NotArm_100 = erased
-- Once.LinCore.VCode.Shape.NoArm._.listOn
d_listOn_128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_listOn_128 v0 ~v1 ~v2 = du_listOn_128 v0
du_listOn_128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_listOn_128 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2790
      (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.recOn
d_recOn_130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_recOn_130 v0 ~v1 ~v2 = du_recOn_130 v0
du_recOn_130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_recOn_130 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2750
      (coe v0)
-- Once.LinCore.VCode.Shape.NoArm._.walkOn
d_walkOn_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_walkOn_134 v0 ~v1 ~v2 = du_walkOn_134 v0
du_walkOn_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_walkOn_134 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2830
      (coe v0)
-- Once.LinCore.VCode.Shape.NoArm.NoArm
d_NoArm_136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 -> ()
d_NoArm_136 = erased
-- Once.LinCore.VCode.Shape.NoArm.notArm?
d_notArm'63'_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_notArm'63'_146 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_notArm'63'_146 v5
du_notArm'63'_146 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_notArm'63'_146 v0
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v1
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v1
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Shape.NoArm.noArm?
d_noArm'63'_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_noArm'63'_156 v0 ~v1 ~v2 v3 = du_noArm'63'_156 v0 v3
du_noArm'63'_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_noArm'63'_156 v0 v1
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
      (coe
         (\ v2 ->
            coe
              du_notArm'63'_146
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.du_arm'63'_896
                 (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432 (coe v1))
-- Once.LinCore.VCode.Shape.NoArm.no-arm
d_no'45'arm_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_574 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'arm_168 = erased
-- Once.LinCore.VCode.Shape.NoArm.RecArm
d_RecArm_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_RecArm_176 = erased
-- Once.LinCore.VCode.Shape.NoArm.RecArms
d_RecArms_180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 -> ()
d_RecArms_180 = erased
-- Once.LinCore.VCode.Shape.NoArm.recArm-by
d_recArm'45'by_190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.T_ArmKey_574 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_recArm'45'by_190 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_recArm'45'by_190 v6 v7
du_recArm'45'by_190 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_recArm'45'by_190 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then case coe v3 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v4
                      -> coe
                           MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                           (coe v2)
                           (coe
                              MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                              (coe
                                 MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                 (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v4))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v3)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
                         -> if coe v4
                              then case coe v5 of
                                     MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v6
                                       -> coe
                                            MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                            (coe v4)
                                            (coe
                                               MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                                               (coe
                                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                  (coe
                                                     MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                     (coe v6))))
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              else coe
                                     seq (coe v5)
                                     (coe
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                        (coe v4)
                                        (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Shape.NoArm.recArm?
d_recArm'63'_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_recArm'63'_222 v0 ~v1 ~v2 v3 v4 v5
  = du_recArm'63'_222 v0 v3 v4 v5
du_recArm'63'_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_recArm'63'_222 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
        -> coe
             du_recArm'45'by_190
             (coe
                MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2750
                   (coe v0) (coe v1) (coe v2))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.du_lfree'63'_1298
                (coe v0) (coe v1) (coe v2))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Shape.NoArm.recArms?
d_recArms'63'_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_recArms'63'_234 v0 ~v1 ~v2 v3 = du_recArms'63'_234 v0 v3
du_recArms'63'_234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_recArms'63'_234 v0 v1
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
      (coe
         (\ v2 ->
            coe
              du_recArm'63'_222 (coe v0)
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.du_arm'63'_896
                 (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432 (coe v1))
-- Once.LinCore.VCode.Shape.NoArm.ListArm
d_ListArm_242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_ListArm_242 = erased
-- Once.LinCore.VCode.Shape.NoArm.ListArms
d_ListArms_246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 -> ()
d_ListArms_246 = erased
-- Once.LinCore.VCode.Shape.NoArm.listArm-by
d_listArm'45'by_256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_listArm'45'by_256 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6
  = du_listArm'45'by_256 v5 v6
du_listArm'45'by_256 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_listArm'45'by_256 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then case coe v3 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v4
                      -> coe
                           MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                           (coe v2)
                           (coe
                              MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                              (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v4)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v3)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
                         -> if coe v4
                              then case coe v5 of
                                     MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v6
                                       -> coe
                                            MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                            (coe v4)
                                            (coe
                                               MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                                               (coe
                                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                  (coe v6)))
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              else coe
                                     seq (coe v5)
                                     (coe
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                        (coe v4)
                                        (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Shape.NoArm.listArms?
d_listArms'63'_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_listArms'63'_278 v0 ~v1 ~v2 v3 = du_listArms'63'_278 v0 v3
du_listArms'63'_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_listArms'63'_278 v0 v1
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
      (coe
         (\ v2 ->
            coe
              du_listArm'45'by_256
              (coe
                 du_recArm'63'_222 (coe v0)
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.du_arm'63'_896
                    (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))))
              (coe
                 MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2790
                    (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432 (coe v1))
-- Once.LinCore.VCode.Shape.NoArm.treeOn
d_treeOn_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_treeOn_286 ~v0 ~v1 ~v2 v3 v4 = du_treeOn_286 v3 v4
du_treeOn_286 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_treeOn_286 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1116
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v4 v5 v6
                  -> case coe v4 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                         -> case coe v7 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v8
                                -> coe
                                     MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2902
                                        (coe v8))
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfree_1120
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v4 v5 v6
                  -> case coe v5 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v7
                         -> coe
                              MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_treeOf_2902
                                 (coe v7))
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.VCode.Shape.NoArm.WalkArm
d_WalkArm_296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> ()
d_WalkArm_296 = erased
-- Once.LinCore.VCode.Shape.NoArm.WalkArms
d_WalkArms_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 -> ()
d_WalkArms_300 = erased
-- Once.LinCore.VCode.Shape.NoArm.walkArm-by
d_walkArm'45'by_310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_walkArm'45'by_310 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_walkArm'45'by_310 v5 v6 v7
du_walkArm'45'by_310 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_walkArm'45'by_310 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then case coe v4 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v5
                      -> coe
                           MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                           (coe v3)
                           (coe
                              MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                              (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v5)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v4)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v5 v6
                         -> if coe v5
                              then case coe v6 of
                                     MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v7
                                       -> coe
                                            MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                            (coe v5)
                                            (coe
                                               MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                                               (coe
                                                  MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                  (coe
                                                     MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                                     (coe v7))))
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              else coe
                                     seq (coe v6)
                                     (case coe v2 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
                                          -> if coe v7
                                               then case coe v8 of
                                                      MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                                                        -> coe
                                                             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                             (coe v7)
                                                             (coe
                                                                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                                                                (coe
                                                                   MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                   (coe
                                                                      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                                      (coe v9))))
                                                      _ -> MAlonzo.RTE.mazUnreachableError
                                               else coe
                                                      seq (coe v8)
                                                      (coe
                                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                                                         (coe v7)
                                                         (coe
                                                            MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26))
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                       _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Shape.NoArm.walkArms?
d_walkArms'63'_346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_walkArms'63'_346 v0 ~v1 ~v2 v3 = du_walkArms'63'_346 v0 v3
du_walkArms'63'_346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_walkArms'63'_346 v0 v1
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
      (coe
         (\ v2 ->
            coe
              du_walkArm'45'by_310
              (coe
                 du_listArm'45'by_256
                 (coe
                    du_recArm'63'_222 (coe v0)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Sim.Base.WhichCall.du_arm'63'_896
                       (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))))
                 (coe
                    MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_listOn_2790
                       (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)))
              (coe
                 MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2830
                    (coe v0) (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
              (coe
                 MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                 (coe
                    du_treeOn_286
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432 (coe v1))
