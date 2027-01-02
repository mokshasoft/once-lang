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

module MAlonzo.Code.Once.LinCore.Bridge.Program.Build where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CanonicalName
import qualified MAlonzo.Code.Once.Compile.Source
import qualified MAlonzo.Code.Once.Denotation.Program
import qualified MAlonzo.Code.Once.IR
import qualified MAlonzo.Code.Once.IRTy
import qualified MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate
import qualified MAlonzo.Code.Once.LinCore.Bridge.IR.Translate
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Grade
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.LinCore.Bridge.Program.Build._._∋[_]_
d__'8715''91'_'93'__14 a0 a1 a2 a3 = ()
-- Once.LinCore.Bridge.Program.Build._.Blk
d_Blk_34 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.Bridge.Program.Build._.Body
d_Body_36 a0 a1 a2 = ()
-- Once.LinCore.Bridge.Program.Build._.Cx
d_Cx_44 a0 = ()
-- Once.LinCore.Bridge.Program.Build._.Defs
d_Defs_46 a0 a1 = ()
-- Once.LinCore.Bridge.Program.Build._.Gd
d_Gd_54 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_54 = erased
-- Once.LinCore.Bridge.Program.Build._.Gr
d_Gr_56 a0 = ()
-- Once.LinCore.Bridge.Program.Build._.Kd
d_Kd_64 a0 = ()
-- Once.LinCore.Bridge.Program.Build._.LTm
d_LTm_76 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_76 = erased
-- Once.LinCore.Bridge.Program.Build._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.Bridge.Program.Build._.Sg
d_Sg_100 a0 = ()
-- Once.LinCore.Bridge.Program.Build._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Bridge.Program.Build._.Sg.cod
d_cod_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_cod_726 (coe v0)
-- Once.LinCore.Bridge.Program.Build._.Sg.dom
d_dom_676 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_676 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_dom_724 (coe v0)
-- Once.LinCore.Bridge.Program.Build._.Sg.env
d_env_678 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_env_678 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_env_722 (coe v0)
-- Once.LinCore.Bridge.Program.Build._.Sg.gr
d_gr_680 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_gr_680 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_gr_720 (coe v0)
-- Once.LinCore.Bridge.Program.Build._.Sg.kd
d_kd_682 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_kd_682 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_kd_718 (coe v0)
-- Once.LinCore.Bridge.Program.Build._.ty
d_ty_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_ty_786 v0
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882 (coe v0)
-- Once.LinCore.Bridge.Program.Build._.grade
d_grade_790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Grade.T_Purity_40 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_grade_790 ~v0 = du_grade_790
du_grade_790 ::
  MAlonzo.Code.Once.Spec.Grade.T_Purity_40 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
du_grade_790
  = coe MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
-- Once.LinCore.Bridge.Program.Build._.⟪_⟫
d_'10218'_'10219'_794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'10218'_'10219'_794 v0
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
      (coe v0)
-- Once.LinCore.Bridge.Program.Build._.Rs
d_Rs_802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 -> ()
d_Rs_802 = erased
-- Once.LinCore.Bridge.Program.Build.dcDom
d_dcDom_812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_dcDom_812 ~v0 v1 = du_dcDom_812 v1
du_dcDom_812 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
du_dcDom_812 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v0
      MAlonzo.Code.Once.Spec.Type.C_Void_20
        -> coe MAlonzo.Code.Once.Spec.Type.C_Unit_18
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v1 v2
        -> coe MAlonzo.Code.Once.Spec.Type.C_Unit_18
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v1 v2
        -> coe MAlonzo.Code.Once.Spec.Type.C_Unit_18
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v4 v5
               -> case coe v4 of
                    MAlonzo.Code.Once.Spec.Grade.C_Zero_8
                      -> coe MAlonzo.Code.Once.Spec.Type.C_Unit_18
                    MAlonzo.Code.Once.Spec.Grade.C_One_10 -> coe v1
                    MAlonzo.Code.Once.Spec.Grade.C_Many_12 -> coe v1
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v1
        -> coe MAlonzo.Code.Once.Spec.Type.C_Unit_18
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v1 v2
        -> coe MAlonzo.Code.Once.Spec.Type.C_Unit_18
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe MAlonzo.Code.Once.Spec.Type.C_Unit_18
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe MAlonzo.Code.Once.Spec.Type.C_Unit_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.dcCod
d_dcCod_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_dcCod_814 ~v0 v1 = du_dcCod_814 v1
du_dcCod_814 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
du_dcCod_814 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v0
      MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe v0
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v1 v2 -> coe v0
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v1 v2 -> coe v0
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v1 v2 v3
        -> coe seq (coe v2) (coe v3)
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v1 -> coe v0
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v1 v2 -> coe v0
      MAlonzo.Code.Once.Spec.Type.C_Int_32 -> coe v0
      MAlonzo.Code.Once.Spec.Type.C_Float_34 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.dcGr
d_dcGr_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_dcGr_886 ~v0 v1 = du_dcGr_886 v1
du_dcGr_886 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
du_dcGr_886 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Type.C_Void_20
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v1 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v1 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v4 v5
               -> coe
                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
                    (coe v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v1
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v1 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build._.dc
d_dc_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_dc_918 v0 ~v1 v2 v3 = du_dc_918 v0 v2 v3
du_dc_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_dc_918 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v2
      MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe v2
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v3 v4 -> coe v2
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v3 v4 -> coe v2
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v3 v4 v5
        -> case coe v4 of
             MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Once.Spec.Grade.C_Zero_8
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
                                    (coe v7))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                    (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Unit_16))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                    (coe v0) (coe (0 :: Integer)) (coe du_dcCod_814 (coe v1))))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                 (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Unit_16)))
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                    (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Unit_16)))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v2
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
                    MAlonzo.Code.Once.Spec.Grade.C_One_10
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
                                    (coe v7))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                    (coe v0)
                                    (coe
                                       MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                                       (coe (0 :: Integer)) (coe v3)))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                    (coe v0) (coe (0 :: Integer)) (coe du_dcCod_814 (coe v1))))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                    (coe v3))))
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                    (coe v0)
                                    (coe
                                       MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                                       (coe (0 :: Integer)) (coe v3))))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v2
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
                    MAlonzo.Code.Once.Spec.Grade.C_Many_12
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
                                    (coe v7))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                    (coe v0)
                                    (coe
                                       MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                                       (coe (0 :: Integer)) (coe v3)))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
                                    (coe v0) (coe (0 :: Integer)) (coe du_dcCod_814 (coe v1))))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                 (coe v0)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                    (coe v3))))
                           (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                    (coe v0)
                                    (coe
                                       MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                                       (coe (0 :: Integer)) (coe v3))))
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v2
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v3 -> coe v2
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v3 v4 -> coe v2
      MAlonzo.Code.Once.Spec.Type.C_Int_32 -> coe v2
      MAlonzo.Code.Once.Spec.Type.C_Float_34 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build._.gdT
d_gdT_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.Spec.Grade.T_Purity_40 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.Spec.Grade.T_Finite_34 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828) ->
  AgdaAny
d_gdT_986 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6 = du_gdT_986 v4 v6
du_gdT_986 ::
  MAlonzo.Code.Once.Spec.Grade.T_Purity_40 ->
  (MAlonzo.Code.Once.Spec.Grade.T_Finite_34 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828) ->
  AgdaAny
du_gdT_986 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Grade.C_fin_42 v2 -> coe v1 v2 erased
      MAlonzo.Code.Once.Spec.Grade.C_eff_44
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build._.dcGd
d_dcGd_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 -> AgdaAny
d_dcGd_1002 ~v0 ~v1 v2 ~v3 v4 = du_dcGd_1002 v2 v4
du_dcGd_1002 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 -> AgdaAny
du_dcGd_1002 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.Spec.Type.C_Void_20
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v2 v3 v4
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v5 v6
               -> coe
                    seq (coe v5)
                    (coe
                       du_gdT_986 (coe v6)
                       (coe
                          (\ v7 v8 ->
                             coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'evω_1580)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250 v1
                                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274)))
                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v2
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v1
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.dcIR
d_dcIR_1078 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.IR.T_IR_16 -> MAlonzo.Code.Once.IR.T_IR_16
d_dcIR_1078 ~v0 v1 v2 = du_dcIR_1078 v1 v2
du_dcIR_1078 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.IR.T_IR_16 -> MAlonzo.Code.Once.IR.T_IR_16
du_dcIR_1078 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v1
      MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe v1
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3 -> coe v1
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3 -> coe v1
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v2 v3 v4
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v5 v6
               -> case coe v5 of
                    MAlonzo.Code.Once.Spec.Grade.C_Zero_8
                      -> coe
                           MAlonzo.Code.Once.IR.C__'8728'__28
                           (coe
                              MAlonzo.Code.Once.IRTy.C__'42'__20
                              (coe
                                 MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24
                                 (coe MAlonzo.Code.Once.IRTy.C_Unit_16) (coe v6)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                    (coe du_dcCod_814 (coe v0))))
                              (coe MAlonzo.Code.Once.IRTy.C_Unit_16))
                           (coe MAlonzo.Code.Once.IR.C_apply_94)
                           (coe
                              MAlonzo.Code.Once.IR.C_'10216'_'44'_'10217'_36
                              (coe
                                 MAlonzo.Code.Once.IR.C__'8728'__28
                                 (MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                                    (coe (0 :: Integer))
                                    (coe MAlonzo.Code.Once.Spec.Type.C_Unit_18))
                                 v1 (coe MAlonzo.Code.Once.IR.C_terminal_72))
                              (coe MAlonzo.Code.Once.IR.C_id_20))
                    MAlonzo.Code.Once.Spec.Grade.C_One_10
                      -> coe
                           MAlonzo.Code.Once.IR.C__'8728'__28
                           (coe
                              MAlonzo.Code.Once.IRTy.C__'42'__20
                              (coe
                                 MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                    (coe v2))
                                 (coe v6)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                    (coe du_dcCod_814 (coe v0))))
                              (coe
                                 MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                 (coe v2)))
                           (coe MAlonzo.Code.Once.IR.C_apply_94)
                           (coe
                              MAlonzo.Code.Once.IR.C_'10216'_'44'_'10217'_36
                              (coe
                                 MAlonzo.Code.Once.IR.C__'8728'__28
                                 (MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                                    (coe (0 :: Integer))
                                    (coe MAlonzo.Code.Once.Spec.Type.C_Unit_18))
                                 v1 (coe MAlonzo.Code.Once.IR.C_terminal_72))
                              (coe MAlonzo.Code.Once.IR.C_id_20))
                    MAlonzo.Code.Once.Spec.Grade.C_Many_12
                      -> coe
                           MAlonzo.Code.Once.IR.C__'8728'__28
                           (coe
                              MAlonzo.Code.Once.IRTy.C__'42'__20
                              (coe
                                 MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                    (coe v2))
                                 (coe v6)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                    (coe du_dcCod_814 (coe v0))))
                              (coe
                                 MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
                                 (coe v2)))
                           (coe MAlonzo.Code.Once.IR.C_apply_94)
                           (coe
                              MAlonzo.Code.Once.IR.C_'10216'_'44'_'10217'_36
                              (coe
                                 MAlonzo.Code.Once.IR.C__'8728'__28
                                 (MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                                    (coe (0 :: Integer))
                                    (coe MAlonzo.Code.Once.Spec.Type.C_Unit_18))
                                 v1 (coe MAlonzo.Code.Once.IR.C_terminal_72))
                              (coe MAlonzo.Code.Once.IR.C_id_20))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v2 -> coe v1
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v2 v3 -> coe v1
      MAlonzo.Code.Once.Spec.Type.C_Int_32 -> coe v1
      MAlonzo.Code.Once.Spec.Type.C_Float_34 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.val
d_val_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Compile.Source.T_Src_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_val_1140 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Compile.Source.C_src_40 v5 v6 v7 v9 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_Co'8314'_892
                (coe v0) (coe (0 :: Integer)) (coe v6)
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4200 (coe v6)
                   (coe v2) (coe v11)))
             (MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_Lq_6722
                (coe v0) (coe v1) (coe v3) (coe (0 :: Integer)) (coe v5) (coe v6)
                (coe v7) (coe v2) (coe v11))
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_eraseL'8314'_1364
                (coe v0) (coe (0 :: Integer)) (coe v6)
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4200 (coe v6)
                   (coe v2) (coe v11)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.k-val
d_k'45'val_1164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Compile.Source.T_Src_8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'val_1164 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Compile.Source.C_src_40 v5 v6 v7 v9 v10 v11
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_Lq'45'blk_6736
                (coe v0) (coe v1) (coe v3) (coe (0 :: Integer)) (coe v5) (coe v6)
                (coe v7) (coe v2) (coe v11))
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_k'45'eraseL'8314'_1466
                (coe v0) (coe (0 :: Integer)) (coe v6)
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_pu_4200 (coe v6)
                   (coe v2) (coe v11)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.sgOf
d_sgOf_1180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706
d_sgOf_1180 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154)
      (coe
         du_dcGr_886
         (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882 (coe v0)
         (coe (0 :: Integer))
         (coe
            du_dcDom_812
            (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v1))))
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882 (coe v0)
         (coe (0 :: Integer))
         (coe
            du_dcCod_814
            (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v1))))
-- Once.LinCore.Bridge.Program.Build.bodyOf
d_bodyOf_1190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542
d_bodyOf_1190 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.d_ty_882
            (coe v0) (coe (0 :: Integer))
            (coe
               du_dcDom_812
               (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v3))))
         (coe
            du_dc_918 (coe v0)
            (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v3))
            (coe
               d_val_1140 (coe v0) (coe v1)
               (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v3))
               (coe v2)
               (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v3))))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886))
      (coe
         du_dcGd_1002
         (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v3))
         (coe
            d_k'45'val_1164 (coe v0) (coe v1)
            (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v3))
            (coe v2)
            (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v3))))
-- Once.LinCore.Bridge.Program.Build._≟Gr_
d__'8799'Gr__1200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799'Gr__1200 ~v0 v1 v2 = du__'8799'Gr__1200 v1 v2
du__'8799'Gr__1200 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du__'8799'Gr__1200 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased)
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.weakR
d_weakR_1216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_weakR_1216 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_weakR_1216
du_weakR_1216 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_weakR_1216
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_map_64
      (coe
         (\ v0 ->
            case coe v0 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
                -> coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_there_756 v2)
              _ -> MAlonzo.RTE.mazUnreachableError))
-- Once.LinCore.Bridge.Program.Build.extendR-at
d_extendR'45'at_1240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_extendR'45'at_1240 ~v0 v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11
  = du_extendR'45'at_1240 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11
du_extendR'45'at_1240 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_extendR'45'at_1240 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v10 v11
        -> if coe v10
             then coe
                    seq (coe v11)
                    (case coe v7 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v12 v13
                         -> if coe v12
                              then coe
                                     seq (coe v13)
                                     (case coe v8 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v14 v15
                                          -> if coe v14
                                               then coe
                                                      seq (coe v15)
                                                      (case coe v9 of
                                                         MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v16 v17
                                                           -> if coe v16
                                                                then coe
                                                                       seq (coe v17)
                                                                       (coe
                                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                                          (coe
                                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_len_736
                                                                                (coe v0))
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_here_746)))
                                                                else coe
                                                                       seq (coe v17)
                                                                       (coe
                                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                                                         _ -> MAlonzo.RTE.mazUnreachableError)
                                               else coe
                                                      seq (coe v15)
                                                      (coe du_weakR_1216 (coe v1 v2 v3 v4 v5))
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                              else coe seq (coe v13) (coe du_weakR_1216 (coe v1 v2 v3 v4 v5))
                       _ -> MAlonzo.RTE.mazUnreachableError)
             else coe seq (coe v11) (coe du_weakR_1216 (coe v1 v2 v3 v4 v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.extendR
d_extendR_1322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_extendR_1322 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_extendR_1322 v1 v2 v3 v4 v5 v6 v7
du_extendR_1322 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_extendR_1322 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_extendR'45'at_1240 (coe v0) (coe v1) (coe v3) (coe v4) (coe v5)
      (coe v6)
      (coe
         MAlonzo.Code.Once.CanonicalName.d__'8799''7580'__4
         (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v2))
         (coe v3))
      (coe
         MAlonzo.Code.Once.IRTy.d__'8799'IRTy__232
         (coe
            MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
            (coe
               du_dcDom_812
               (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v2))))
         (coe v4))
      (coe
         MAlonzo.Code.Once.IRTy.d__'8799'IRTy__232
         (coe
            MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
            (coe
               du_dcCod_814
               (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v2))))
         (coe v5))
      (coe
         du__'8799'Gr__1200
         (coe
            du_dcGr_886
            (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v2)))
         (coe v6))
-- Once.LinCore.Bridge.Program.Build.ETProg
d_ETProg_1336 a0 = ()
data T_ETProg_1336
  = C_etProg_1350 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
                  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
                   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
                   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
                   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
                   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
-- Once.LinCore.Bridge.Program.Build.ETProg.L
d_L_1344 ::
  T_ETProg_1336 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
d_L_1344 v0
  = case coe v0 of
      C_etProg_1350 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.ETProg.defs
d_defs_1346 ::
  T_ETProg_1336 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
d_defs_1346 v0
  = case coe v0 of
      C_etProg_1350 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.ETProg.rs
d_rs_1348 ::
  T_ETProg_1336 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rs_1348 v0
  = case coe v0 of
      C_etProg_1350 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.exprTable
d_exprTable_1352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  T_ETProg_1336
d_exprTable_1352 v0 v1
  = case coe v1 of
      []
        -> coe
             C_etProg_1350 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_732)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572)
             (coe
                (\ v2 v3 v4 v5 ->
                   coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
      (:) v2 v3
        -> coe
             C_etProg_1350
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734
                (coe d_L_1344 (coe d_exprTable_1352 (coe v0) (coe v3)))
                (coe d_sgOf_1180 (coe v0) (coe v2)))
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578
                (d_defs_1346 (coe d_exprTable_1352 (coe v0) (coe v3)))
                (d_bodyOf_1190
                   (coe v0) (coe d_L_1344 (coe d_exprTable_1352 (coe v0) (coe v3)))
                   (coe d_rs_1348 (coe d_exprTable_1352 (coe v0) (coe v3))) (coe v2)))
             (coe
                du_extendR_1322
                (coe d_L_1344 (coe d_exprTable_1352 (coe v0) (coe v3)))
                (coe d_rs_1348 (coe d_exprTable_1352 (coe v0) (coe v3))) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.irE
d_irE_1366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6
d_irE_1366 ~v0 v1 = du_irE_1366 v1
du_irE_1366 ::
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6
du_irE_1366 v0
  = coe
      MAlonzo.Code.Once.Denotation.Program.C_irFun_24
      (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v0))
      (coe
         MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
         (coe
            du_dcDom_812
            (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v0))))
      (coe
         MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56 (coe (0 :: Integer))
         (coe
            du_dcCod_814
            (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v0))))
      (coe
         du_dcIR_1078
         (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v0))
         (coe
            MAlonzo.Code.Once.Compile.Source.d_srcIR_44
            (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v0))
            (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v0))))
-- Once.LinCore.Bridge.Program.Build.tblOf
d_tblOf_1370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Denotation.Program.T_IRFun_6]
d_tblOf_1370 ~v0 = du_tblOf_1370
du_tblOf_1370 ::
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Denotation.Program.T_IRFun_6]
du_tblOf_1370
  = coe MAlonzo.Code.Data.List.Base.du_map_22 (coe du_irE_1366)
-- Once.LinCore.Bridge.Program.Build.Graded
d_Graded_1374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 -> ()
d_Graded_1374 = erased
-- Once.LinCore.Bridge.Program.Build.GradedRef
d_GradedRef_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> ()
d_GradedRef_1394 = erased
-- Once.LinCore.Bridge.Program.Build.TypeIn
d_TypeIn_1496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> ()
d_TypeIn_1496 = erased
-- Once.LinCore.Bridge.Program.Build.NamesOK
d_NamesOK_1514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> ()
d_NamesOK_1514 = erased
-- Once.LinCore.Bridge.Program.Build.apart-ref
d_apart'45'ref_1530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_apart'45'ref_1530 = erased
-- Once.LinCore.Bridge.Program.Build.TypedBodies
d_TypedBodies_1552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> ()
d_TypedBodies_1552 = erased
-- Once.LinCore.Bridge.Program.Build.GradedBodies
d_GradedBodies_1562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> ()
d_GradedBodies_1562 = erased
-- Once.LinCore.Bridge.Program.Build.Found
d_Found_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 -> ()
d_Found_1574 = erased
-- Once.LinCore.Bridge.Program.Build.FoundRef
d_FoundRef_1590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> ()
d_FoundRef_1590 = erased
-- Once.LinCore.Bridge.Program.Build.SrcsDecl
d_SrcsDecl_1690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> ()
d_SrcsDecl_1690 = erased
-- Once.LinCore.Bridge.Program.Build.srcOrder
d_srcOrder_1700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_srcOrder_1700 ~v0 v1 v2 = du_srcOrder_1700 v1 v2
du_srcOrder_1700 ::
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
du_srcOrder_1700 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_srcOrder_1700 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.mainCore
d_mainCore_1714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_mainCore_1714 v0 ~v1 v2 v3 v4 = du_mainCore_1714 v0 v2 v3 v4
du_mainCore_1714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_mainCore_1714 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Spec.Sub.C_sub'45'void_14
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964)
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_callM_2188
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160)
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                   (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Unit_16))
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                   (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Void_18))
                (coe
                   v1
                   (MAlonzo.Code.Once.Spec.Name.d_bare_14
                      (coe ("main" :: Data.Text.Text)))
                   (coe MAlonzo.Code.Once.IRTy.C_Unit_16)
                   (coe MAlonzo.Code.Once.IRTy.C_Void_18)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160)))
      MAlonzo.Code.Once.Spec.Sub.C_sub'45'arr_40 v11 v12 v13
        -> case coe v2 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v14 v15 v16
               -> case coe v15 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v17 v18
                      -> case coe v12 of
                           MAlonzo.Code.Once.Spec.Sub.C_sub'45'void_14
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184)
                                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lzero_964)
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_callM_2188
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
                                        (coe v18))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                        (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Unit_16))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                        (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Void_18))
                                     (coe
                                        v1
                                        (MAlonzo.Code.Once.Spec.Name.d_bare_14
                                           (coe ("main" :: Data.Text.Text)))
                                        (coe MAlonzo.Code.Once.IRTy.C_Unit_16)
                                        (coe MAlonzo.Code.Once.IRTy.C_Void_18)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
                                           (coe v18))))
                           MAlonzo.Code.Once.Spec.Sub.C_sub'45'unit_20
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Bridge.Expr.Translate.du_callM_2188
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
                                     (coe v18))
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                     (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Unit_16))
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.d_'10218'_'10219'_1002
                                     (coe v0) (coe MAlonzo.Code.Once.IRTy.C_Unit_16))
                                  (coe
                                     v1
                                     (MAlonzo.Code.Once.Spec.Name.d_bare_14
                                        (coe ("main" :: Data.Text.Text)))
                                     (coe MAlonzo.Code.Once.IRTy.C_Unit_16)
                                     (coe MAlonzo.Code.Once.IRTy.C_Unit_16)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Bridge.IR.Translate.du_grade_1000
                                        (coe v18)))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.MainGraded
d_MainGraded_1738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> ()
d_MainGraded_1738 = erased
-- Once.LinCore.Bridge.Program.Build.MainFound
d_MainFound_1762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 -> ()
d_MainFound_1762 = erased
-- Once.LinCore.Bridge.Program.Build.Bridged
d_Bridged_1788 a0 a1 a2 a3 = ()
data T_Bridged_1788
  = C_constructor_1840 [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
                       AgdaAny AgdaAny
                       MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
                       AgdaAny MAlonzo.Code.Once.Spec.Type.T_Ty_8
                       MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8
-- Once.LinCore.Bridge.Program.Build.Bridged.tl
d_tl_1818 ::
  T_Bridged_1788 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_tl_1818 v0
  = case coe v0 of
      C_constructor_1840 v1 v2 v3 v4 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.Bridged.gb
d_gb_1820 :: T_Bridged_1788 -> AgdaAny
d_gb_1820 v0
  = case coe v0 of
      C_constructor_1840 v1 v2 v3 v4 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.Bridged.sd
d_sd_1822 :: T_Bridged_1788 -> AgdaAny
d_sd_1822 v0
  = case coe v0 of
      C_constructor_1840 v1 v2 v3 v4 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.Bridged.nd
d_nd_1824 ::
  T_Bridged_1788 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_nd_1824 v0
  = case coe v0 of
      C_constructor_1840 v1 v2 v3 v4 v5 v6 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.Bridged.tb
d_tb_1826 :: T_Bridged_1788 -> AgdaAny
d_tb_1826 v0
  = case coe v0 of
      C_constructor_1840 v1 v2 v3 v4 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.Bridged.mty
d_mty_1828 :: T_Bridged_1788 -> MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_mty_1828 v0
  = case coe v0 of
      C_constructor_1840 v1 v2 v3 v4 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.Bridged.mpm
d_mpm_1830 ::
  T_Bridged_1788 -> MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8
d_mpm_1830 v0
  = case coe v0 of
      C_constructor_1840 v1 v2 v3 v4 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Program.Build.Bridged.mg
d_mg_1832 :: T_Bridged_1788 -> AgdaAny
d_mg_1832 = erased
-- Once.LinCore.Bridge.Program.Build.Bridged.mf
d_mf_1834 :: T_Bridged_1788 -> AgdaAny
d_mf_1834 = erased
-- Once.LinCore.Bridge.Program.Build.Bridged.tbl-eq
d_tbl'45'eq_1836 ::
  T_Bridged_1788 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tbl'45'eq_1836 = erased
-- Once.LinCore.Bridge.Program.Build.Bridged.mir
d_mir_1838 ::
  T_Bridged_1788 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mir_1838 = erased
